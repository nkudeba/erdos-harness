import Lean
open Lean Parser

/-- Token spans as Lean itself reads them: `kind start end` in bytes, up to the first lexical error. -/
partial def lexAll (pm : ParserModuleContext) (toks : TokenTable) (input : String) : Array String := Id.run do
  let ictx := mkInputContext input "<x>"
  let mut out := #[]
  let mut s := whitespace.run ictx pm toks (mkParserState input)
  if s.hasError then return #[s!"error {s.pos.byteIdx}"]
  repeat
    if ictx.atEnd s.pos then break
    let start := s.pos
    s := (tokenFn []).run ictx pm toks { s with stxStack := .empty }
    if s.hasError then
      out := out.push s!"error {start.byteIdx}"; break
    let stx := s.stxStack.back
    let a := (stx.getPos?.getD start).byteIdx
    let b := (stx.getTailPos?.getD s.pos).byteIdx
    if stx.isToken "/--" || stx.isToken "/-!" then
      s := (finishCommentBlock (pushMissingOnError := false) 1).run ictx pm toks s
      if s.hasError then
        out := out.push s!"error {start.byteIdx}"; break
      out := out.push s!"doc {a} {s.pos.byteIdx}"
      s := whitespace.run ictx pm toks s
      if s.hasError then
        out := out.push s!"error {s.pos.byteIdx}"; break
    else
      let k := if stx.isOfKind strLitKind then "string" else if stx.isOfKind charLitKind then "char" else "token"
      out := out.push s!"{k} {a} {b}"
      if s.pos == start then
        out := out.push s!"error {start.byteIdx}"; break
  return out

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Lean}] {} (loadExts := true)
  let pm : ParserModuleContext := { env, options := {} }
  let toks := getTokenTable env
  let txt ← IO.FS.readFile args[0]!
  for t in txt.splitOn "\x01" do
    IO.println (" | ".intercalate (lexAll pm toks t).toList)

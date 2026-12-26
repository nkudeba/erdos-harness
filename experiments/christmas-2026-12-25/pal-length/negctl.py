import cert,subprocess,random
x,B,S,cl,N=cert.build(3,14); open("certs/ctl.cnf","w").write(f"p cnf {N} {len(cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in cl))
P=open("certs/n3_T13.drup").read().split("\n")
open("certs/ctl1.drup","w").write("\n".join(P)); print("satisfiable formula with a proof of another:",subprocess.run(["./certs/rupbin","certs/ctl.cnf","certs/ctl1.drup"],capture_output=True,text=True).stdout.strip())
open("certs/ctl2.drup","w").write("0\n"); print("bare empty clause:",subprocess.run(["./certs/rupbin","certs/n3_T13.cnf","certs/ctl2.drup"],capture_output=True,text=True).stdout.strip())
adds=[i for i,l in enumerate(P) if l and not l.startswith("d")]; Q=[l for i,l in enumerate(P) if i not in set(adds[:len(adds)//2])]
open("certs/ctl3.drup","w").write("\n".join(Q)); print("first half of the lemmas removed:",subprocess.run(["./certs/rupbin","certs/n3_T13.cnf","certs/ctl3.drup"],capture_output=True,text=True).stdout.strip())

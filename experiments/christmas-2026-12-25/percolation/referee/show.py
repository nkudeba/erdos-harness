import json,sys
B=r'C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert/'
for n in ['SS_7_upper','SU_18_upper','EU_10_lower','V_square_lower']:
    c=json.load(open(B+n+'/cert.json'))
    print(n,{k:v for k,v in c.items() if k not in('path','segments','patches')})
    print(' path',c['path'])
    for s in c['segments']:
        print(' ',s['seg'],[(k) for k in s if k not in('seg','patches')],[(p['name'],p['m'],{k:v for k,v in p.items() if k not in('name','m','delta','flow')}) for p in s['patches']],s['patches'][0]['delta'] if n=='SU_18_upper' and s['seg'] in(0,8) else '')
    for k,p in c['patches'].items(): print(' ',k,len(p['terminals']),len(p['interior']),len(p['edges']),len(p['symmetries']),list(p), p['edges'] if k.startswith('SU') else '', p['terminals'] if k.startswith('SU') else '')

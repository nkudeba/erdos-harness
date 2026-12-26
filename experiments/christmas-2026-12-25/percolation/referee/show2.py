import json
B=r'C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert/'
for n in ['V_triangular_lower','V_triangular_upper','V_square_lower','V_square_upper','V_honeycomb_lower','V_honeycomb_upper']:
    c=json.load(open(B+n+'/cert.json')); print(n,c['lattice'],c['side'],c['D'],c['p'],c['types'],len(c['path']),c['path'][0],c['path'][-1],{(p['name'],p['m']) for s in c['segments'] for p in s['patches']})
    for k,p in c['patches'].items(): print('  ',k,len(p['terminals']),len(p['interior']),len(p['edges']),'T',p['terminals'],'I',p['interior'], [e[:2] for e in p['edges']] if 'honey' in n and 'lower' in n else '')

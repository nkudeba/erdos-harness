s=open('damage.py').read().split("if 'forge' not in")[0]
s+="""
# forgery 2: degree m = -1, so that no coefficient is checked at all; claim p_c >= 0.45 for (3^3,4^2), no flow files
E=json.load(open(S+'percA_cert/EU_10_lower/cert.json')); M=40; a=(45000,45000,45000); b=(46980,52980,28400)
E['p']='45000/100000'; E['path']=[[a[t]+(b[t]-a[t])*i//M for t in range(3)] for i in range(M+1)]; E['U']=1
E['segments']=[{'seg':i,'patches':[{'name':'EU_10','m':-1,'delta':[-1]*13,'flow':'none.%d'}]} for i in range(M)]
run('FORGED_m_minus_1',E,{},())
"""
exec(s)

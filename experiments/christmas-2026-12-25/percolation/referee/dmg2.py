import re
s=open('damage.py').read().split("if 'forge' not in")[0]
s+="""
C=cp(); C['lattice']='TR'; C['types']=['a','d']; run('wrong lattice TR',C,f3,(3,4))
C=cp(); C['patches']['SS_7']['interior'].append(C['patches']['SS_7']['terminals'].pop()); run('terminal called interior',C,f3,(3,4))
C=cp(); C['patches']['SS_7']['edges'].pop(11); run('interior edge removed',C,f3,(3,4))
"""
exec(s)

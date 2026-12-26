s=open('damage.py').read().split("if 'forge' not in")[0]
s+="""
C=cp(); q=C['segments'][3]['patches']; q.append(dict(q[0])); run('same patch used twice',C,f3,(3,4))
"""
exec(s)

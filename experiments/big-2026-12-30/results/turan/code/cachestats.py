import pickle, collections
info=pickle.load(open('lazy2cache_n10.pkl','rb'))
tot=0; lev=collections.Counter(); dist=0
for c,(a,codes,ws,auts) in info.items():
    dist+=len(codes); lev[c.bit_count()]+=1
print('infos',len(info),'avg distinct neighbour classes',dist/len(info))
print('levels', sorted(lev.items()))

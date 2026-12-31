import pickle
a = set(pickle.load(open('tc/t1_open_m9.pkl', 'rb'))); b = set(pickle.load(open('tc/t1_open_m9_rp.pkl', 'rb')))
print('replay open set equals original:', a == b, len(a), len(b))
ya = pickle.load(open('tc/ystate_n10_S9.pkl', 'rb'))[('g1',)]['refuted']
yb = pickle.load(open('tc/ystate_n10_S9_rp.pkl', 'rb'))[('g1',)]['refuted']
print('replay region refutations equal original:', ya == yb)

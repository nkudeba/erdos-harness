"""add the candidates refuted by tc/ysolve.py (key g1) to the T=1 (11,9) state as facts := 0."""
import pickle, os
TAG = os.environ.get('TAG', '')
sf = f'tc/t1_k11_{TAG}_state.pkl' if TAG else 'tc/t1_k11_state.pkl'
st = pickle.load(open(sf, 'rb'))
ys = pickle.load(open(f'tc/ystate_n10_S9{"_" + TAG if TAG else ""}.pkl', 'rb'))[('g1',)]
opn = pickle.load(open(f'tc/t1_open_m9{"_" + TAG if TAG else ""}.pkl', 'rb'))
new = [K for K in opn if K in ys['refuted'] and K not in st[9]['refuted']]
st[9]['refuted'] += new
pickle.dump(st, open(sf, 'wb'))
print('added', len(new), 'facts; m=9 refuted list now', len(st[9]['refuted']))

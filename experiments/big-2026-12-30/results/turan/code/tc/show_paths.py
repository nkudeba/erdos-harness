import pickle, sys
st = pickle.load(open(sys.argv[1], 'rb'))
for k, v in st.items():
    if k[0] == 'paths': print(k, len(v), 'min depth', min((len(p) for p in v), default=None))

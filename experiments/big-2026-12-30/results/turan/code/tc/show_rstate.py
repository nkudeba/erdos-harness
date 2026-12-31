import pickle, sys
st = pickle.load(open(sys.argv[1], 'rb'))
print({k: (v if isinstance(v, str) else len(v)) for k, v in st.items()})

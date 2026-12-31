import ctypes, ctypes.wintypes, pickle, sys, time
class PMC(ctypes.Structure):
    _fields_=[('cb',ctypes.wintypes.DWORD),('PageFaultCount',ctypes.wintypes.DWORD),('PeakWorkingSetSize',ctypes.c_size_t),('WorkingSetSize',ctypes.c_size_t),('QuotaPeakPagedPoolUsage',ctypes.c_size_t),('QuotaPagedPoolUsage',ctypes.c_size_t),('QuotaPeakNonPagedPoolUsage',ctypes.c_size_t),('QuotaNonPagedPoolUsage',ctypes.c_size_t),('PagefileUsage',ctypes.c_size_t),('PeakPagefileUsage',ctypes.c_size_t)]
def mem():
    p=PMC(); p.cb=ctypes.sizeof(PMC)
    k=ctypes.windll.kernel32; k.GetCurrentProcess.restype=ctypes.c_void_p; k.K32GetProcessMemoryInfo.argtypes=[ctypes.c_void_p, ctypes.c_void_p, ctypes.wintypes.DWORD]; k.K32GetProcessMemoryInfo(k.GetCurrentProcess(), ctypes.byref(p), p.cb)
    return p.PeakWorkingSetSize/1e6, p.WorkingSetSize/1e6
t=time.time()
info=pickle.load(open('lazy2cache_n10.pkl','rb'))
print(len(info), 'infos; peak/current MB', mem(), 'load s', round(time.time()-t,1))

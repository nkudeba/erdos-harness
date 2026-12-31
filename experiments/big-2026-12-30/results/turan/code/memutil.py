import ctypes, ctypes.wintypes
class PMC(ctypes.Structure):
    _fields_=[('cb',ctypes.wintypes.DWORD),('PageFaultCount',ctypes.wintypes.DWORD),('PeakWorkingSetSize',ctypes.c_size_t),('WorkingSetSize',ctypes.c_size_t),('QuotaPeakPagedPoolUsage',ctypes.c_size_t),('QuotaPagedPoolUsage',ctypes.c_size_t),('QuotaPeakNonPagedPoolUsage',ctypes.c_size_t),('QuotaNonPagedPoolUsage',ctypes.c_size_t),('PagefileUsage',ctypes.c_size_t),('PeakPagefileUsage',ctypes.c_size_t)]
def mem():
    """(peak, current) working set of this process in MB"""
    p=PMC(); p.cb=ctypes.sizeof(PMC)
    k=ctypes.windll.kernel32; k.GetCurrentProcess.restype=ctypes.c_void_p
    k.K32GetProcessMemoryInfo.argtypes=[ctypes.c_void_p, ctypes.c_void_p, ctypes.wintypes.DWORD]
    k.K32GetProcessMemoryInfo(k.GetCurrentProcess(), ctypes.byref(p), p.cb)
    return (round(p.PeakWorkingSetSize/1e6), round(p.WorkingSetSize/1e6))

import ctypes, numpy as np, os
L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'libcore.so'))
L.c_area.restype=ctypes.c_double; L.c_area.argtypes=[ctypes.POINTER(ctypes.c_double)]
def setup(ns,kg=64):
    arr=(ctypes.c_int*len(ns))(*ns); L.c_setup(len(ns),arr,kg)
def area(p):
    a=(ctypes.c_double*len(p))(*p); return L.c_area(a)
def wn(p):
    a=(ctypes.c_double*len(p))(*p); return L.c_witness_n(a)

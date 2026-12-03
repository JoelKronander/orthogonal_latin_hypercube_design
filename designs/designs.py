"""Reads the designs of this folder.

    from designs import all_designs
    for name, rows in all_designs(): ...

A design is a list of rows (runs); columns are factors.  Every file olh<n>_<k>[_tag].txt holds one design
with n runs and k columns in the integer scaling of the paper: the levels of a design with n runs are
-(n-1), -(n-3), ..., n-1.
"""
import os, re

HERE = os.path.dirname(os.path.abspath(__file__))

def read_txt(path):
    return [[int(v) for v in line.split()] for line in open(path) if line.strip()]

def all_designs():
    """(name, rows) for every file olh<n>_<k>[_tag].txt."""
    for fn in sorted(os.listdir(HERE)):
        if re.fullmatch(r'olh\d+_\d+(_\w+)?\.txt', fn):
            yield fn[:-4], read_txt(os.path.join(HERE, fn))

def design(n, k, tag=''):
    """The design of the file olh<n>_<k><tag>.txt."""
    return read_txt(os.path.join(HERE, 'olh%d_%d%s.txt' % (n, k, tag)))

"""Reads the designs of this folder.

    from designs import all_designs
    for name, rows in all_designs(): ...

A design is a list of rows (runs); columns are factors.  all_designs() gives every design in the integer
scaling of the paper: the levels of a design with n runs are -(n-1), -(n-3), ..., n-1.  The files
olh11_8.txt and, for odd n, designs_fc.json store the centred levels -(n-1)/2, ..., (n-1)/2, which are
half of these.
"""
import json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))

def read_txt(path):
    return [[int(v) for v in line.split()] for line in open(path) if line.strip()]

def integer_scaling(rows):
    n = len(rows)
    if n % 2 == 1 and max(r[0] for r in rows) == (n - 1) // 2:
        return [[2 * v for v in r] for r in rows]
    return rows

def text_files():
    """(name, rows as stored) for every file olh<n>_<k>[_tag].txt."""
    for fn in sorted(os.listdir(HERE)):
        if re.fullmatch(r'olh\d+_\d+(_\w+)?\.txt', fn):
            yield fn[:-4], read_txt(os.path.join(HERE, fn))

def four_circulant_file():
    """The designs from four circulant blocks: n, k, block_order, border_rows, sequences, border, rows."""
    return json.load(open(os.path.join(HERE, 'designs_fc.json')))

def all_designs():
    for name, rows in text_files():
        yield name, integer_scaling(rows)
    for e in four_circulant_file():
        yield 'designs_fc.json %d,%d' % (e['n'], e['k']), integer_scaling(e['rows'])

def design(n, k, tag=''):
    """The design of the file olh<n>_<k><tag>.txt, in the integer scaling."""
    return integer_scaling(read_txt(os.path.join(HERE, 'olh%d_%d%s.txt' % (n, k, tag))))

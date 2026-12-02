"""Figure 5 of the paper until 1 December 2026: the points u_i of the second proof of Theorem 5 by Jung's theorem (the projections of the unit vectors
onto the space orthogonal to the columns and to the all-ones vector) for four designs.

    python3 figure_shadows.py          writes figure_shadows.png

A filled circle is a point that several runs share, with their number; an open circle is the point of a
single run; the cross is the origin.  Runs with the same point are at squared distance 2S, and the farther
apart two points are, the nearer the two runs.  The designs with three dimensions are drawn in parallel
projection, with the edges between the four block points dashed."""
import os, sys
from collections import OrderedDict
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'designs'))
from designs import design, four_circulant_file, integer_scaling
FC = {(v['n'], v['k']): integer_scaling(v['rows']) for v in four_circulant_file()}

def shadow(X):
    n, k = X.shape
    lev = sorted(X[:, 0].tolist())
    if lev != list(range(-(n - 1), n, 2)): X = 2 * X          # centred levels, odd n
    S = n * (n * n - 1) / 3.0
    assert (X.T @ X == round(S) * np.eye(k)).all()
    P = np.eye(n) - np.ones((n, n)) / n - (X @ X.T) / S        # the projection
    groups = OrderedDict()
    for i in range(n): groups.setdefault(tuple(np.round(P[i], 9)), []).append(i)
    reps = [g[0] for g in groups.values()]; sizes = [len(g) for g in groups.values()]
    w, V = np.linalg.eigh(P[np.ix_(reps, reps)]); o = np.argsort(-w)
    C = V[:, o[:3]] * np.sqrt(np.maximum(w[o[:3]], 0))
    C = np.hstack([C, np.zeros((C.shape[0], 3 - C.shape[1]))])
    assert n - 1 - k <= 3
    return C, sizes

def rot(ax, ay):
    cx, sx, cy, sy = np.cos(ax), np.sin(ax), np.cos(ay), np.sin(ay)
    return np.array([[1, 0, 0], [0, cx, -sx], [0, sx, cx]]) @ np.array([[cy, 0, sy], [0, 1, 0], [-sy, 0, cy]])

panels = [('16 runs, 14 columns', np.array(design(16, 14))),
          ('29 runs, 26 columns', np.array(design(29, 26))),
          ('56 runs, 52 columns', np.array(FC[(56, 52)])),
          ('52 runs, 48 columns', np.array(FC[(52, 48)]))]
fig, axes = plt.subplots(1, 4, figsize=(11, 3.1), dpi=200)
ink, fill, soft = '#222222', '#4a6fa5', '#b5b5b5'
for ax, (title, X) in zip(axes, panels):
    C, sizes = shadow(X)
    d = int((np.abs(C).max(axis=0) > 1e-9).sum())
    if d == 3: C = C @ rot(0.50, 0.65).T
    m = np.abs(C[:, :2]).max()
    P2 = C[:, :2] / m
    order = np.argsort(C[:, 2])
    heavy = [i for i, s in enumerate(sizes) if s > 1]
    if d == 3:
        for a in range(len(heavy)):
            for b in range(a + 1, len(heavy)):
                ax.plot(*zip(P2[heavy[a]], P2[heavy[b]]), color=soft, lw=0.8, ls=(0, (3, 3)), zorder=1)
    for i in order:
        ax.plot([0, P2[i, 0]], [0, P2[i, 1]], color=soft, lw=0.8, zorder=1)
    ax.plot([0], [0], marker='+', color=ink, ms=7, mew=1.0, zorder=2)
    for i in order:
        if sizes[i] > 1:
            ax.scatter([P2[i, 0]], [P2[i, 1]], s=40 + 14 * sizes[i], color=fill, edgecolor=ink, lw=0.8, zorder=3)
            ax.annotate(str(sizes[i]), P2[i], xytext=(0, 0), textcoords='offset points', ha='center', va='center',
                        color='white', fontsize=8.5, zorder=4)
        else:
            ax.scatter([P2[i, 0]], [P2[i, 1]], s=55, facecolor='white', edgecolor=ink, lw=1.3, zorder=3)
    ax.set_title(title, fontsize=10, color=ink)
    ax.set_xlim(-1.35, 1.35); ax.set_ylim(-1.35, 1.35); ax.set_aspect('equal'); ax.axis('off')
fig.tight_layout()
out = os.path.join(HERE, 'figure_shadows.png')
fig.savefig(out, facecolor='white')
print('written', out)

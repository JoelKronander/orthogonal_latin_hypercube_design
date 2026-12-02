"""Figure of Section 4.2 of the paper: the 8 corners of a cube, seen along the direction (1, 2, 4), are at
8 equally spaced heights -7, -5, ..., 7.  usage: python3 figure_cube.py out.png"""
import itertools, sys
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

w = np.array([1.0, 2.0, 4.0])
V = [np.array(s, float) for s in itertools.product([-1, 1], repeat=3)]
levels = sorted(int(w @ v) for v in V)
assert levels == [-7, -5, -3, -1, 1, 3, 5, 7]
h = np.array([1.0, -0.9, 0.2]); h -= (h @ w) / (w @ w) * w; h /= np.linalg.norm(h)   # a horizontal direction
P = [(2.6 * (h @ v), w @ v) for v in V]
INK, GRID, EDGE, DOT = "#1a1a1a", "#b9bec6", "#5b6470", "#1f5fa8"
fig, ax = plt.subplots(figsize=(5.2, 4.6), dpi=200)
X0 = 6.3
for lv in levels:
    ax.plot([-5.2, X0], [lv, lv], color=GRID, lw=0.6, zorder=1)
    ax.text(X0 + 0.25, lv, f"{lv}".replace("-", "−"), va="center", ha="left", fontsize=9, color=INK)
ax.plot([X0, X0], [-7.6, 7.6], color=INK, lw=1.0, zorder=2)
for lv in levels: ax.plot([X0 - 0.12, X0 + 0.12], [lv, lv], color=INK, lw=1.0, zorder=2)
for i, j in itertools.combinations(range(8), 2):
    if np.abs(V[i] - V[j]).sum() == 2:
        ax.plot([P[i][0], P[j][0]], [P[i][1], P[j][1]], color=EDGE, lw=1.2, zorder=3)
for v, (x, y) in zip(V, P):
    ax.scatter([x], [y], s=34, color=DOT, zorder=5)
    lab = "(" + ", ".join("+" if c > 0 else "−" for c in v) + ")"
    ax.text(x - 0.42, y + 0.45, lab, fontsize=8, color=INK, ha="right", va="center", zorder=6)
ax.set_xlim(-6.4, 7.6); ax.set_ylim(-8.4, 8.4); ax.set_aspect("equal"); ax.axis("off")
fig.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.99)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'figure_cube.png')
fig.savefig(OUT, facecolor="white")
print("ok: heights", levels)

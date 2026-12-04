"""Figure of Section 5 of the paper: the design with 4 runs and 2 columns as the shadow of a regular
tetrahedron.  The runs are (-3,-1), (-1,3), (1,-3), (3,1); the third coordinate is sqrt(5) e_i with
e = (1,-1,-1,1), the two classes of Theorem 6.  usage: python3 figure_simplex.py out.png"""
import sys, itertools
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

R = np.array([[-3, -1], [-1, 3], [1, -3], [3, 1]], float)
e = np.array([1, -1, -1, 1], float)
assert abs(R.T @ R - 20 * np.eye(2)).max() < 1e-9 and abs(R.sum(0)).max() < 1e-9
T = np.column_stack([R, np.sqrt(5) * e])
D = [(T[i] - T[j]) @ (T[i] - T[j]) for i, j in itertools.combinations(range(4), 2)]
assert max(abs(d - 40) for d in D) < 1e-9          # regular tetrahedron, squared edge 2S = 40
LIFT = 8.0
fig = plt.figure(figsize=(5.4, 5.0), dpi=200)
ax = fig.add_subplot(111, projection="3d")
ax.view_init(elev=24, azim=-58)
INK, GRID, BLUE, ORANGE = "#1a1a1a", "#b9bec6", "#1f5fa8", "#c2571a"
for v in (-3, -1, 1, 3):                            # the grid of levels in the plane
    ax.plot([v, v], [-4.2, 4.2], [0, 0], color=GRID, lw=0.7, zorder=1)
    ax.plot([-4.2, 4.2], [v, v], [0, 0], color=GRID, lw=0.7, zorder=1)
col = lambda i, j: BLUE if e[i] == e[j] == 1 else ORANGE if e[i] == e[j] == -1 else "#5b6470"
for i, j in itertools.combinations(range(4), 2):
    same = e[i] == e[j]
    ax.plot(*zip(T[i] + [0, 0, LIFT], T[j] + [0, 0, LIFT]), color=col(i, j), lw=2.2 if same else 1.0, zorder=5)
    ax.plot([R[i, 0], R[j, 0]], [R[i, 1], R[j, 1]], [0, 0], color=col(i, j), lw=2.2 if same else 1.0, zorder=3)
for i in range(4):
    c = BLUE if e[i] == 1 else ORANGE
    ax.plot([R[i, 0]] * 2, [R[i, 1]] * 2, [0, T[i, 2] + LIFT], color="#5b6470", lw=0.7, ls=(0, (3, 3)), zorder=2)
    ax.scatter(*(T[i] + [0, 0, LIFT]), s=30, color=c, depthshade=False, zorder=6)
    ax.scatter(R[i, 0], R[i, 1], 0, s=30, color=c, depthshade=False, zorder=6)
    ax.text(R[i, 0] * 1.42, R[i, 1] * 1.42, 0, "(%d, %d)" % tuple(R[i]), fontsize=8.5, color=INK, ha="center", va="center", zorder=7)
ax.set_box_aspect((1, 1, 1.35)); ax.set_xlim(-4.6, 4.6); ax.set_ylim(-4.6, 4.6); ax.set_zlim(0, 12.4); ax.set_axis_off()
fig.subplots_adjust(left=-0.1, right=1.1, bottom=-0.08, top=1.1)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'figure_simplex.png')
fig.savefig(OUT, facecolor="white")
print("ok: orthogonal columns, zero sums, regular tetrahedron with squared edge 40")

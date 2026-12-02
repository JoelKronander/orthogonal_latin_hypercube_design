"""Figure 1 of the paper: the 24 vectors with the entries -3, -1, 1, 3 in some order, drawn in the
three-dimensional space of vectors that sum to zero.  They are the vertices of a truncated octahedron.
Two orthogonal columns (a design with 4 runs and 2 columns) are marked.
usage: python3 figure_permutohedron.py out.png"""
import itertools, sys
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

H = np.array([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]) / 2.0   # orthonormal, orthogonal to (1,1,1,1)
V = [np.array(p) for p in itertools.permutations([-3, -1, 1, 3])]
P = [H @ v for v in V]
a, b = np.array([-3, -1, 1, 3]), np.array([-1, 3, -3, 1])
assert a @ b == 0
edges = [(i, j) for i in range(24) for j in range(i) if (V[i] - V[j]) @ (V[i] - V[j]) == 8]
assert len(edges) == 36

fig = plt.figure(figsize=(5.2, 4.6), dpi=200)
ax = fig.add_subplot(111, projection="3d")
ELEV, AZIM = 52, -62
ax.view_init(elev=ELEV, azim=AZIM)
view = np.array([np.cos(np.radians(ELEV)) * np.cos(np.radians(AZIM)), np.cos(np.radians(ELEV)) * np.sin(np.radians(AZIM)), np.sin(np.radians(ELEV))])
depth = [p @ view for p in P]
lo, hi = min(depth), max(depth)
shade = lambda t: 0.25 + 0.75 * (t - lo) / (hi - lo)
for i, j in edges:
    s = shade((depth[i] + depth[j]) / 2)
    ax.plot(*zip(P[i], P[j]), color="#5b6470", lw=0.9, alpha=s, zorder=1)
for p, t in zip(P, depth):
    ax.scatter(*p, s=9, color="#5b6470", alpha=shade(t), depthshade=False, zorder=2)
for v, col, lab, ha in [(a, "#1f5fa8", "(−3, −1, 1, 3)", "right"), (b, "#c2571a", "(−1, 3, −3, 1)", "left")]:
    p = H @ v
    ax.plot([0, p[0]], [0, p[1]], [0, p[2]], color=col, lw=2.0, zorder=5)
    ax.scatter(*p, s=42, color=col, depthshade=False, zorder=6)
    q = 1.13 * p
    ax.text(q[0], q[1], q[2], lab, color="#1a1a1a", fontsize=8.5, zorder=7, ha=ha, va="top")
ua, ub = H @ a / np.linalg.norm(H @ a), H @ b / np.linalg.norm(H @ b)
sq = np.array([0.55 * ua, 0.55 * (ua + ub), 0.55 * ub])
ax.plot(sq[:, 0], sq[:, 1], sq[:, 2], color="#1a1a1a", lw=0.9, zorder=6)
ax.scatter(0, 0, 0, s=14, color="#1a1a1a", depthshade=False, zorder=6)
ax.text(-0.35, 0.45, 0, "0", fontsize=8.5, color="#1a1a1a")
ax.set_box_aspect((1, 1, 1))
lim = 4.3
ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_zlim(-lim, lim)
ax.set_axis_off()
fig.subplots_adjust(left=-0.03, right=1.21, bottom=-0.12, top=1.12)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'figure_permutohedron.png')
fig.savefig(OUT, facecolor="white")
print("wrote", OUT, "| vertices", len(V), "| edges", len(edges), "| a.b =", a @ b)

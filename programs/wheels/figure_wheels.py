"""Figure of Section 4.2 of the paper: the rule of Theorem 3 for 16 runs as weights on two wheels.
The contrasts chi(0, tau^i) and chi(1, tau^i), i = 0..6, are the slots of two wheels.  The column u(1) puts the
weights 1, 8 on the slots 0, 6 of the first wheel and -4, 2 on the slots 0, 1 of the second; u(tau) is the same
stencil turned by one slot.  v(1) puts 4, -2 and 1, 8 on the same four slots.
The script checks that the 14 weight vectors u(g), v(g) are mutually orthogonal.
usage: python3 figure_wheels.py out.png"""
import sys, math, itertools
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

Q = 7
def u(i):   # weights of u(tau^i): {(wheel, slot): weight}
    return {(0, i % Q): 1, (0, (i - 1) % Q): 8, (1, i % Q): -4, (1, (i + 1) % Q): 2}
def v(i):
    return {(0, i % Q): 4, (0, (i - 1) % Q): -2, (1, i % Q): 1, (1, (i + 1) % Q): 8}
cols = [u(i) for i in range(Q)] + [v(i) for i in range(Q)]
dot = lambda a, b: sum(w * b.get(k, 0) for k, w in a.items())
assert all(dot(a, b) == 0 for a, b in itertools.combinations(cols, 2))
assert all(sorted(abs(w) for w in c.values()) == [1, 2, 4, 8] for c in cols)

INK, GREY, BLUE, ORANGE = "#1a1a1a", "#8a9099", "#1f5fa8", "#c2571a"
fig, ax = plt.subplots(figsize=(6.6, 3.9), dpi=200)
A, B = u(0), u(1)
for wheel, cx, name in [(0, -1.75, "contrasts χ(0, τⁱ)"), (1, 1.75, "contrasts χ(1, τⁱ)")]:
    th = np.linspace(0, 2 * math.pi, 200)
    ax.plot(cx + np.cos(th), np.sin(th), color=GREY, lw=0.8, zorder=1)
    ax.text(cx, 1.78, name, ha="center", va="center", fontsize=9.5, color=INK)
    for i in range(Q):
        a = math.pi / 2 - 2 * math.pi * i / Q
        x, y = cx + math.cos(a), math.sin(a)
        shared = (wheel, i) in A and (wheel, i) in B
        ax.scatter([x], [y], s=210, facecolor="white", edgecolor=INK if shared else GREY, linewidth=1.6 if shared else 0.8, zorder=3)
        ax.text(x, y, str(i), ha="center", va="center", fontsize=8, color=GREY, zorder=4)
        if (wheel, i) in A:
            ax.text(cx + 1.33 * math.cos(a), 1.33 * math.sin(a), f"{A[(wheel, i)]:+d}".replace("-", "−"), ha="center", va="center", fontsize=11, color=BLUE, fontweight="bold")
        if (wheel, i) in B:
            ax.text(cx + 0.66 * math.cos(a), 0.66 * math.sin(a), f"{B[(wheel, i)]:+d}".replace("-", "−"), ha="center", va="center", fontsize=11, color=ORANGE, fontweight="bold")
ax.text(-1.0, -1.75, "outside: the weights of u(1)", color=BLUE, fontsize=9, ha="center", va="center")
ax.text(1.35, -1.75, "inside: the weights of u(τ)", color=ORANGE, fontsize=9, ha="center", va="center")
ax.text(0, -2.12, "shared slots: 1 · 8 + 2 · (−4) = 0", color=INK, fontsize=9.5, ha="center", va="center")
ax.set_xlim(-3.3, 3.3); ax.set_ylim(-2.35, 2.0); ax.set_aspect("equal"); ax.axis("off")
fig.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.99)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'figure_wheels.png')
fig.savefig(OUT, facecolor="white")
print("ok: the 14 weight vectors are mutually orthogonal")

# Five files of the ATLAS project

The five Lean files under `NumberTheory/Padics/` are copied, unchanged, from the library `MathlibExt` of
the ATLAS project of Meta, https://github.com/facebookresearch/atlas-lean, commit
`4d7a85821f755d0bbaa9f00c1d7a747e07f5f1a1` (29 November 2026). `LICENSE` and `NOTICE` are the files of
that repository at the same commit. The licence is Apache 2.0; its first line says that the codebase is
not intended for use to train, fine-tune, distill, evaluate or otherwise develop ML models.

| File | Lines | SHA-256 (first 16 hex digits) |
|---|---|---|
| `NumberTheory/Padics/HilbertSymbol.lean` | 104 | `21ccd8196a541390` |
| `NumberTheory/Padics/HilbertSymbol/Units.lean` | 181 | `aa04b49d792ea154` |
| `NumberTheory/Padics/HilbertSymbol/OddFormula.lean` | 530 | `9513e1c4d0b11da7` |
| `NumberTheory/Padics/HilbertSymbol/TwoFormula.lean` | 423 | `fb09c87cee8dcd08` |
| `NumberTheory/Padics/HilbertSymbol/Bilinear.lean` | 392 | `5aeb4ac0ff0d8bd9` |

They define the Hilbert symbol of a field and of the p-adic numbers (`hilbertSymbol`,
`padicHilbertSymbol`) and prove its symmetry, its value by an explicit formula at odd primes and at 2
(Serre, *A Course in Arithmetic*, Chapter III, Theorem 1), and that it is multiplicative in each
argument (Chapter III, Theorem 2). They import Mathlib only. `../OLH_hilbert.lean` is the one file of
ours that imports them.

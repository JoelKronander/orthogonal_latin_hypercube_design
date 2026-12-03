# The paper

The LaTeX source of *On the maximum number of columns of an orthogonal Latin hypercube: upper bounds and
designs that attain them*.

```sh
latexmk -pdf olh.tex
```

builds `olh.pdf` (pdfLaTeX, standard packages). The four figures are read from the folders of the programs
that draw them, `../programs/permutohedron`, `../programs/simplex`, `../programs/cube` and
`../programs/wheels`.

| File | Contents |
|---|---|
| `olh.tex` | Preamble, notation and the order of the parts |
| `sec0-abstract.tex` to `sec6-conjecture.tex` | Abstract and Sections 1 to 6, with the statement on the use of AI tools |
| `appA-designs.tex`, `designs-listing.tex` | Appendix A: the sequences and borders of the designs of Theorem 2 |
| `appB-proofs.tex`, `appB-proofs-2.tex` | Appendix B: the proofs of Theorem 1 (b) and of Theorems 3 to 6 |
| `appC-verification.tex` | Appendix C: what is checked in Lean and what by programs |
| `example16.tex` | The design with 16 runs printed in Section 4.1 |
| `references.tex` | The reference list; `\cy{key}{text}` in the text links to its entries |
| `checkmode.tex` | Sets the figures and the table in the text at the place where they are mentioned; also a switch for a build without hyphenation, for comparing the text of the PDF with another copy |

The text is that of the working document of the paper at its revision 2503. When the source was written,
the words, the numbers and the mathematical symbols of the LaTeX files were compared with that text, in
order, by a script; they agree.

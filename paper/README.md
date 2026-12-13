# The paper

The LaTeX source of *On the maximum number of columns of an orthogonal Latin hypercube: upper bounds and
designs that attain them*.

```sh
latexmk -pdf olh.tex
```

builds [`olh.pdf`](olh.pdf) (pdfLaTeX, standard packages), which is kept in this folder. The figure is
read from the folder of the program that draws it, `../programs/simplex`.

| File | Contents |
|---|---|
| `olh.tex` | Preamble, notation and the order of the parts |
| `sec0-abstract.tex` to `sec6-conjecture.tex` | Abstract and Sections 1 to 6, with the statement on the use of AI tools |
| `appA-designs.tex`, `designs-listing.tex` | Appendix A: the sequences and borders of the designs of Theorem 2 |
| `appB-verification.tex` | Appendix B: what is checked in Lean and what by programs |
| `references.tex` | The reference list; `\cy{key}{text}` in the text links to its entries |
| `checkmode.tex` | Sets the table in the text at the place where it is mentioned; also a switch for a build without hyphenation, for comparing the text of the PDF with another copy |

The text is that of the working document of the paper at its revision 3000. When the source was written,
the words, the numbers and the mathematical symbols of the LaTeX files were compared with that text, in
order, by a script; they agree.

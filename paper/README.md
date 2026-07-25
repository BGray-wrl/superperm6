# Paper

Three documents, same result, three lengths.

| file | length | what it is |
|---|---|---|
| `superperm6.tex` / `.pdf` | 18 pp | the full manuscript |
| `superperm6-synopsis.tex` / `.pdf` | 7 pp | complete logical skeleton, proofs compressed, every step pinned to the Lean theorem that discharges it |
| `superperm6-note.tex` / `.pdf` | 1 p | summary note |

`make` builds all three (TeX Live with BibTeX; no shell escape, no downloaded
style file, no generated figure).  `superperm6.bbl` is checked in so the
manuscript also compiles with a single `pdflatex` pass, as arXiv expects.

The synopsis and the note carry their own bibliographies and need no BibTeX
pass.

## Before external submission

The author field is deliberately blank in all three documents.  Fill in the
author name, and add affiliation, email, ORCID, funding and
conflict-of-interest statements, a repository DOI, and a distribution license
as the venue requires.  None of these affect the compiled mathematics.

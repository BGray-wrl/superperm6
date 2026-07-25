.PHONY: all clean

all: superperm6.pdf superperm6-synopsis.pdf superperm6-note.pdf

superperm6.pdf: superperm6.tex references.bib
	pdflatex -interaction=nonstopmode -halt-on-error superperm6.tex
	bibtex superperm6
	pdflatex -interaction=nonstopmode -halt-on-error superperm6.tex
	pdflatex -interaction=nonstopmode -halt-on-error superperm6.tex

# The companion documents carry their own bibliographies; no bibtex pass.
superperm6-synopsis.pdf: superperm6-synopsis.tex
	pdflatex -interaction=nonstopmode -halt-on-error superperm6-synopsis.tex
	pdflatex -interaction=nonstopmode -halt-on-error superperm6-synopsis.tex

superperm6-note.pdf: superperm6-note.tex
	pdflatex -interaction=nonstopmode -halt-on-error superperm6-note.tex

clean:
	rm -f *.aux *.blg *.log *.out

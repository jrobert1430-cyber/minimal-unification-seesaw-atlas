.PHONY: all verify-lean verify-py paper clean

LEAN ?= $(shell command -v lean 2>/dev/null || echo $(HOME)/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean)
UV ?= uv
PDFLATEX ?= pdflatex
BIBTEX ?= bibtex

all: verify-lean verify-py paper

verify-lean:
	$(LEAN) M8_G3_Unification.lean

verify-py:
	$(UV) run --with sympy python3 verify/verify_mv_rges.py
	$(UV) run --with numpy --with scipy python3 verify/m8_complete_atlas.py

paper:
	cd paper && $(PDFLATEX) -interaction=nonstopmode main.tex \
	  && $(BIBTEX) main \
	  && $(PDFLATEX) -interaction=nonstopmode main.tex \
	  && $(PDFLATEX) -interaction=nonstopmode main.tex

clean:
	rm -f paper/*.aux paper/*.log paper/*.bbl paper/*.blg paper/*.out \
	      paper/*.toc paper/*.fls paper/*.fdb_latexmk paper/*.synctex.gz

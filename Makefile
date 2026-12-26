# The article, the Lean and the fixtures, run from this folder.
#   make            the article, the Lean and the fixtures (make all); the Lean built is the committed Lean, and
#                   make generate writes it again from the Q++ sources
#   make article    the article, latex/article.pdf
#   make lean       the kernel of Q++, Mathlib from its cache, every library of the Lake project built, no sorry outside
#                   the Challenge, and the axiom audits (lean/check.sh); its work folder is WORK, as in
#                   `make lean WORK=/tmp/check`
#   make build      the Lake project (lake exe cache get, lake build)
#   make palomar    the Palomar entry checked in Lean's kernel (lake comparator), which needs bubblewrap
#   make tests      the module sources checked and the fixtures of every module on its rows (tests/run.py)
#   make generate   the Lean written again from the Q++ sources (lean/generate.py); `make regenerated` also checks that
#                   it is the committed Lean, byte for byte
#   make clean      removes the article's build files, but not the PDF; make distclean removes everything built here
# The article needs a TeX distribution with latexmk and BibTeX; the Lean needs Lean 4.35.0 (lean/lean-toolchain) and
# Mathlib (lean/lake-manifest.json, from its build cache); the generator and the fixtures need Python 3.12 or later and
# its standard library alone.

PYTHON ?= python3
WORK ?=

.PHONY: all article lean build palomar tests generate regenerated clean distclean

all: article lean tests

article:
	cd latex && latexmk -pdf -interaction=nonstopmode -halt-on-error article.tex

lean:
	bash lean/check.sh $(WORK)

build:
	cd lean && lake exe cache get && lake build

palomar:
	cd lean && lake comparator --config palomar/comparator.json

tests:
	$(PYTHON) tests/run.py

generate:
	$(PYTHON) lean/generate.py

regenerated:
	$(PYTHON) lean/generate.py --check

clean:
	cd latex && latexmk -c article.tex

distclean:
	cd latex && latexmk -C article.tex && rm -f article.bbl
	rm -rf lean/.lake lean/qpp/lean/.lake lean/.memo

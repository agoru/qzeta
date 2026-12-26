# Sources of "Zeta functions and monodromy of degenerate hypersurface singularities over the positive rationals: least action and spectrum as dual readings"

[![Checks](https://github.com/agoru/qzeta/actions/workflows/checks.yml/badge.svg?branch=v2)](https://github.com/agoru/qzeta/actions/workflows/checks.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24585453.svg)](https://doi.org/10.5281/zenodo.24585453)

This repository holds the LaTeX source and the formal sources of the article

> Agostino Russo, *Zeta functions and monodromy of degenerate hypersurface singularities over the positive rationals:
> least action and spectrum as dual readings*, preprint, 2026, [doi:10.5281/zenodo.24569077](https://doi.org/10.5281/zenodo.24569077),

in its second version, [doi:10.5281/zenodo.24716719](https://doi.org/10.5281/zenodo.24716719). It contains the article
in LaTeX, the Q++ modules that state its results, the generator that writes their Lean 4 statements and proofs, the
generated Lean, the fixtures that test each statement on exact rational data, and a Palomar entry that states the
article's theorems on Igusa's local zeta function over Mathlib's own objects.

The article studies the topological and Igusa zeta functions and the monodromy of the hypersurface singularities
$f=h^{k_0}\varepsilon+g+f'$ in $n$ variables whose tangent cone is a power of a form $h$ of degree $\delta$ with smooth
projective zero set $\Sigma$, and whose next form $g$, of degree $k_0\delta+d$, cuts $\Sigma$ in a smooth complete
intersection; for $k_0\ge2$ they are degenerate for their Newton polyhedron. For every $d\ge1$, with Igusa's zeta
function at almost all primes, it gives closed formulas for both zeta functions and for the multiplicities of the roots
of the monodromy, proves the local monodromy conjecture, and shows that the candidate pole of the corner is a pole of
the topological zeta function except at $(n,\delta,k_0,d)=(4,1,2,1)$, where only Igusa's keeps it. It extends the
formulas to tangent cones $\prod_ih_i^{a_i}$ with singular, reducible zero sets, and gives Igusa's zeta function with a
character of a product of $k\ge2$ members $y^{m-1}z-x^m=c_iy^m$ of a pencil, whose candidate $-3/(mk)$ is a pole exactly
when $m=2$ and $\omega^{2k}=1$.

## Layout

| path | content |
|---|---|
| `latex/` | the article: `article.tex` and its bibliography `duals.bib`, the source of the second version, its text as deposited |
| `lean/` | the Lake project of the formalization (Lean 4.35.0 and Mathlib); `lean/README.md` describes its folders |
| `lean/modules/` | the Q++ modules: `M/M.qpp` states the results of one section of the article as *rows*; `igusa/` holds the Q++ sources of the formed corner, from which the Palomar entry proves its theorems on it |
| `lean/qpp/` | the Q++ language: the generator (Python 3, standard library alone), its reference `README.md`, its kernel `qpp/lean` (a Lake package on Lean core alone), the closer tables and the examples |
| `lean/palomar/` | the Palomar entry: `Challenge.lean`, `Solution.lean` and `comparator.json`; `lean/formalization.yaml` holds its metadata |
| `tests/` | the fixtures, `tests/fixtures/M` for the module `M`: exact rational data for its rows, each with its expected verdict; `tests/run.py` checks them; `tests/README.md` says how |
| `Makefile` | the commands below, each as a target of `make` |
| `.github/workflows/` | `checks.yml`, which runs the checks below on every push and every proposed change, and `palomar-preflight.yml`, which runs the Palomar pipeline on demand |

## Building

`make` builds the article, the Lean and the fixtures: `make article` runs `latexmk -pdf article.tex` in `latex/` and
writes `latex/article.pdf` (a TeX distribution with `latexmk` and BibTeX), `make lean` builds and checks the Lean, and
`make tests` runs the fixtures. The Lean generated from the Q++ sources is committed, so `make` builds it as it is;
`make generate` writes it again from the sources, and `make regenerated` checks that it is the committed Lean, byte
for byte.

## Checking

The commands run from the repository root.

| what | command | target of `make` |
|---|---|---|
| build every Lean library, allow no `sorry` outside the Challenge, audit the axioms, replay the kernel's checks in three kernels | `bash lean/check.sh [WORK]` | `make lean` |
| build the Lake project | `cd lean && lake exe cache get && lake build` | `make build` |
| check the Palomar entry in Lean's kernel | `cd lean && lake comparator --config palomar/comparator.json` | `make palomar` |
| check the module sources and the fixtures of every module, in exact arithmetic | `python3 tests/run.py` | `make tests` |
| write the Lean again from the Q++ sources | `python3 lean/generate.py` | `make generate` |
| write the Lean again from the Q++ sources, and check that it is the committed Lean, byte for byte | `python3 lean/generate.py --check` | `make regenerated` |
| run the tests of the generator | `cd lean && python3 -m pytest qpp/tests -q` | |

The Lean needs Lean 4.35.0 (`lean/lean-toolchain`; elan installs it on first use) and Mathlib v4.35.0
(`lean/lake-manifest.json`), taken from its build cache by `lake exe cache get`. The generator and the fixtures need
Python 3.12 or later and its standard library alone; the tests of the generator need pytest. `lean/check.sh` ends with
`ALL GOOD` and `tests/run.py` with `ALL True` when they pass. `lake comparator` runs the build it checks inside
`bubblewrap`.

## What is checked

Each numbered lemma, theorem and corollary of the article has rows in its Q++ module, and Lean checks the rows. A row
is a labelled identity or inequality of the statement over the counts (the positive integers), the nonnegative
rationals and the positive rationals. Its Lean statement and proof are generated from the module. Each row is stated
twice in the Lean of its module, `lean/QppModules/Name.lean`: in the namespace `QppMathlib` over the rationals of
Mathlib, where it is proved, and in the namespace `Qpp.Modules` over the words of the kernel of Q++, where it is proved
from the first through the bridge `lean/QppBridge`. For the theorems on zeta functions and monodromy, the rows are the
rational identities of masses and counts on which the residues and the multiplicities are read; the geometric, p-adic
and topological steps that join them are proved in the article.

Igusa's local zeta function of the formed corner is checked as a theorem of its own, in the Palomar entry. A cited fact
that a proof uses enters the Lean as a theorem of Mathlib or as a hypothesis, never as an axiom, and the proofs use no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## The Palomar entry

The entry for [Palomar](https://palomar-registry.org) is `lean/palomar/`. `Challenge.lean` imports Mathlib alone, writes
out its definitions, and states the selected theorems with `sorry`: the article's theorems on Igusa's local zeta
functions of two families of germs, at a prime $p$, for the Haar measure of $\mathbb Z_p^n$ of total mass one.

The formed corner $f=h^{k_0}(1+e)+g+t$, with integer coefficients, at a prime $p$ where the hypotheses hold at the
points over $\mathbb F_p$, and its local zeta function $Z_0(s)=\int_{(p\mathbb Z_p)^n}|f|_p^s\,dx$ (`IgusaCorner`):

- `rational`, `continuation`: the rational form of $Z_0$ in $T=p^{-s}$, the part on $Z_0$ of Theorem 5.2(i) and
  Theorem 5.10(iii), and its meromorphic continuation;
- `pole`, `above`, `alwaysPole`: Theorem 5.2(iii), the candidate $s_S=-\nu_S/N_S$ is a pole exactly when $h$ has a
  nonzero zero modulo $p$, for $\delta<n$ with $s_S>-1$ and for $\delta>n$, and for $\delta<n$ it is one at every such
  prime, by the theorem of Chevalley and Warning;
- `wall`: Corollary 5.4, the count form of Theorem 5.2(iv) at a good prime: at $\delta=n$, $-1/k_0$ is a pole of
  order two exactly when $h$ has a nonzero zero modulo $p$;
- `minusOne`: the part on $Z_0$ of Theorem 5.2(vii), when $s_S=-1$, $-1$ is a pole of order two exactly when a number
  of points over $\mathbb F_p$ is not zero.

The product $f=\prod_{i=1}^k(y^{m-1}z-x^m+c_iy^m)$ of $k\ge2$ members of a pencil of plane curves with one base
point, with $c_i\in\mathbb Z_p$, and its zeta functions with a character $\omega$ of $\mathbb Z_p^\times$ trivial on
$1+p\mathbb Z_p$ (`IgusaPencil`), at every prime:

- `pencilHomogeneous`, `pencilVanish`, `pencilReduction`, `vpow`, `etaChar`: Theorem 5.28(i), the reduction to one
  member, $Z_f(\omega)=Z_G(\omega^k)(ks)+M\,(Z_\eta(\omega)-Z_{v^k}(\omega))$, and the terms in one variable;
- `memberVanish`, `memberChar`, `memberOne`: Theorem 5.28(ii), the closed forms of one member;
- `pencilContinuation`, `pencilPole`: Theorem 5.28(iii), for distinct $c_i$, $Z_0(s,\omega)$ extends to a meromorphic
  function on $\mathbb C$, and the candidate $-3/(mk)$ of the exceptional plane is a pole exactly when $m=2$ and
  $\omega^{2k}=1$.

**Why these theorems.** The monodromy conjecture asks that every pole of $Z_0$ give an eigenvalue of the monodromy; a
resolution gives a list of candidate poles, many of which are not poles, and the work on a family is to decide which
candidates are poles and of which order. For $n\ge3$ with $\delta\ge2$, and for $n=2$ with $\delta\ge3$, when
$\Sigma=\{h=0\}$ is smooth the form $h$ is not a monomial in any linear coordinates; in every system of coordinates at
the origin the face of weight one of the Newton polyhedron of the formed corner carries its initial form, the power
$k_0\ge2$ of such a form, which is singular on the torus, so the germ is degenerate for its Newton polyhedron and the
formula of Denef and Hoornaert for non-degenerate polynomials does not apply. The cases $\delta=1$, where $f$ is
semiquasihomogeneous (Zúñiga-Galindo), and $n=2$, plane curves (Loeser), are classical, and the theorems include them.
The tangent cone $h^{k_0}$ is not reduced, where those of the superisolated and of the Lê–Yomdin singularities, two
families on which the monodromy conjecture has been studied, are. Denef's formula reads $Z_0$ on an embedded
resolution at almost all primes; the theorems hold at every prime at which the hypotheses hold at the points over
$\mathbb F_p$, give the numerator of $Z_0$ on three numbers of points over $\mathbb F_p$, and decide the candidate
$s_S$ of the corner and the two walls where it meets another candidate, where the pole has order two. The pencil is
degenerate for its Newton polyhedron in its coordinates, as its edge from $x^{mk}$ to $(y^{m-1}z)^k$ carries
$(y^{m-1}z-x^m)^k$; the theorems give its zeta functions with a character at every prime at which the $c_i$ are
$p$-integral and for every such character, where the monodromy conjecture for them is known at almost all primes for
$k\ge3$ (Rodrigues and Veys), and decide its candidate $-3/(mk)$.

`Solution.lean` proves the theorems on the formed corner from the Q++ theorems of the formed corner
(`lean/QppIgusa`, generated from `lean/modules/igusa`) through the one-way bridge `lean/QppBridge/Igusa`, which reads
the classes, the counts and the series of those theorems over Mathlib: the Haar measure of the classes of $\mathbb Z_p^n$,
Denef's relation, and the meromorphic orders. It proves the theorems on the pencil in `lean/QppBridge/Pencil`, over
Mathlib: the angular component and the characters, the Haar measure of $\mathbb Z_p$ under units and affine maps, the
integrals in one, two and three variables, the closed forms and the meromorphic orders. Among the theorems of Mathlib,
the bridges use the irreducibility of $X^N-p$ by the criterion of Eisenstein, the theorem of Chevalley and Warning,
Lagrange's bound on the roots of a polynomial over a field, the uniqueness of the Haar measure and the identity theorem
for meromorphic functions. `lake comparator` checks in
Lean's kernel that the Solution proves the statements of the Challenge with no axiom outside `propext`, `Quot.sound` and
`Classical.choice`; the workflow `checks.yml` runs the same check in the external kernels NanoDa and con-ron as well.
`lean/formalization.yaml` holds the entry's metadata, and names every clause of the article that the entry states, and
every one that it does not.

**What the entry does not state.** The article's main results on the topological zeta function $Z_{top,0}$, on the
monodromy and on the local monodromy conjecture (its closed forms of $Z_{top,0}$ and their residues, the exception
$(n,\delta,k_0,d)=(4,1,2,1)$, the multiplicities of the roots of the monodromy, the Milnor number, the theorems on one
level of the tower and on contacts, and the monodromy of the pencil, Theorem 5.28(iv)) are not in the entry, because
Mathlib has no embedded resolution of singularities, no Euler characteristic of a complex variety, no Milnor fibration
and no Bernstein-Sato polynomial; a definition of these objects written for the entry from the data of a resolution
would stand in for the standard notion. Their rows, the rational identities and
inequalities on which the article reads them, are generated and proved in `lean/QppModules` (`Corner.lean` for
Theorem 5.2, and the others by module), and `lean/formalization.yaml` lists each of these clauses as not formalized.
So do the statements on Igusa's zeta functions that the entry does not state: of the formed corner at every prime
and with a character, and of the germs of the other sections; and the clauses at every large prime, which need the
Weil bounds.

## How to cite

Russo, A. (2026). *Zeta functions and monodromy of degenerate hypersurface singularities over the positive rationals:
least action and spectrum as dual readings*. Zenodo. https://doi.org/10.5281/zenodo.24569077

The DOI resolves to the latest version of the article; the sources are archived at Zenodo under
[doi:10.5281/zenodo.24585453](https://doi.org/10.5281/zenodo.24585453), which stands for all their versions.
`CITATION.cff` gives the same in the Citation File Format.

## Licence

The code (`lean/`, but `lean/modules/`; `tests/run.py`, the `Makefile` and the workflows) is under the Apache License
2.0 (`LICENSE`). The article (`latex/`), the Q++ modules (`lean/modules/`), the fixtures (`tests/fixtures/`) and the
documentation (the Markdown files) are under the Creative Commons Attribution 4.0 International License
(`LICENSE-docs.txt`). The copyright notice is in `NOTICE`.

## Use of AI tools

The sources were written with AI agents (Claude Code, with Anthropic's Claude models) under the direction of the
article's author. The article's statement on the use of AI tools describes how.

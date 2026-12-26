# The Lake project

The formalization of the article in Lean 4.35.0 over Mathlib v4.35.0 (`lean-toolchain`, `lake-manifest.json`), with
the Q++ sources it is generated from. The generator runs in this folder, the root of its sources and of the Lake
project: `python3 generate.py` writes the generated Lean below from `modules/`, and `python3 generate.py --check`
fails unless it is the committed Lean, byte for byte.

## The Palomar entry

`palomar/Challenge.lean` imports Mathlib alone and states seventeen theorems of the article with `sorry`;
`palomar/Solution.lean` proves them, and `lake comparator --config palomar/comparator.json` checks that it proves the
same statements with no axiom beyond `propext`, `Quot.sound` and `Classical.choice`. Seven are on Igusa's local zeta
function $Z_0$ of the formed corner $f=h^{k_0}(1+e)+g+t$ (`IgusaCorner`; Theorem 5.2 (i) and (iii), Corollary 5.4 and
Theorem 5.10 (iii)): its rational form in $T=p^{-s}$ with a numerator read on three numbers of points over
$\mathbb F_p$, its meromorphic continuation, whether the candidate $s_S=-\nu_S/N_S$ is a pole, and whether the walls
$\delta=n$ and $s_S=-1$ are poles of order two. Ten are on the product of $k\ge2$ members of a pencil of plane curves
with one base point and its zeta functions with a character (`IgusaPencil`; Theorem 5.28 (i) to (iii)): the reduction
to one member, the closed forms of one member, and that the candidate $-3/(mk)$ of the exceptional plane is a pole
exactly when $m=2$ and $\omega^{2k}=1$. `formalization.yaml` names every clause of the article that the entry states
and every one that it does not.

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

## The folders

| path | content |
|---|---|
| `modules/M/M.qpp` | the module `M` in Q++, with the modules it uses (`uses`); its fixtures are `../tests/fixtures/M` |
| `modules/igusa/` | the Q++ sources of the formed corner: its statement `statement/igusa.qpp` (`thm:igusa`), its proofs `proof/*.qpp`, and `palomar/solution.qpp`, which proves each item of the statement |
| `modules/macros.tex`, `modules/references.bib`, `modules/both_signs.toml`, `modules/enumerations.toml` | the macros and the bibliography that the modules read, and the two lists that the generator reads |
| `qpp/` | the Q++ language: the generator (`kernel.py`, `modlean.py` for the modules, `modfix.py` for their fixtures, `modules.py` for the check of the sources), its reference `qpp/README.md`, its tests `qpp/tests`, the examples `qpp/examples` and the closer tables `qpp/closers` (for each declaration, the tactic that closes each step of its generated proof) |
| `qpp/lean/` | the kernel of Q++, a Lake package on Lean core alone, required by this project as a path package: the counts as an inductive type, the masses (the positive rationals) as pairs of counts, finite sums and the tactics that replay certificates; `QppTests` holds its checks |
| `QppModules/` | generated, one file per module (`Corner.lean` for `modules/corner/corner.qpp`); `QppModules.lean` imports them all |
| `QppIgusa/` | generated, one file per file of `modules/igusa` (`Walls.lean` for `modules/igusa/proof/walls.qpp`), in parts under 10,000 lines (`Above/Part1.lean`, ...) |
| `QppBridge/` | the bridge: the words of the kernel of Q++ read over Mathlib, as equivalences, with one transport lemma per word; `QppBridge/Igusa/` is the bridge of the Palomar entry, which reads the classes, the counts and the series of `QppIgusa` over Mathlib (the Haar measure of the classes of `ℤ_p ^ n`, Denef's relation, the series, the meromorphic orders, the walls) and holds the definitions of the Challenge verbatim (`Defs.lean`); `QppBridge/Pencil/` proves the theorems of the entry on the pencil over Mathlib (the angular component, the Haar measure of `ℤ_p` under units and affine maps, the integrals in one, two and three variables, the closed forms, the meromorphic orders) and holds the definitions of its part of the Challenge verbatim (`Defs.lean`) |
| `QppExamples/` | the Lean of the examples of the language (`qpp/examples`), over Mathlib and over the kernel |
| `palomar/` | the Palomar entry: `Challenge.lean` (Mathlib alone; the statements, with `sorry`), `Solution.lean` (their proofs: on the formed corner from `QppIgusa` through `QppBridge.Igusa`, on the pencil from `QppBridge.Pencil`) and `comparator.json` |
| `formalization.yaml` | the metadata of the entry: its scope, the clauses of the article it states and those it does not, its sources, its fidelity |
| `Axioms.lean`, `QppBridge/Axioms.lean`, `QppExamples/*Axioms.lean` | the axiom audits; `audit.py` runs them, with one more written for `QppIgusa`, the bridges of the entry and the entry |
| `check.sh` | the whole check: the kernel of Q++ and its checks, Mathlib from its cache, every library built, no `sorry` outside the Challenge, the axiom audits, and the kernel's checks replayed in Lean's kernel, NanoDa and con-ron; it ends with `ALL GOOD` |
| `generate.py` | the generated Lean written again from the Q++ sources |

The libraries of `lakefile.toml`: `QppModules`, `QppExamples` and `QppBridge` (the default targets), `QppIgusa`,
`QppBridgeIgusa` and `QppBridgePencil` (the Lean of `modules/igusa` and the bridges of the entry, which the entry builds), and
`Palomar` (`palomar/`, built by `lake build Palomar` and judged by `lake comparator --config palomar/comparator.json`).

Each row of a module is stated twice in its file of `QppModules`: in the namespace `QppMathlib`, over the rationals and
the naturals of Mathlib, where it is proved; and in the namespace `Qpp.Modules`, over the words of the kernel of Q++,
where it is proved from the first through the bridge. The Lean of `modules/igusa` states each of its rows once, over the
naturals and the rationals of Mathlib, in the namespace `Qpp.Name`.

Commands, from this folder:

```
lake exe cache get                          # the build of Mathlib, from its cache
lake build                                  # the kernel, the bridge, the modules and the examples
lake build Palomar                          # QppIgusa, the bridges of the entry and the entry
lake comparator --config palomar/comparator.json
python3 -m qpp.modlean corner               # writes QppModules/Corner.lean from modules/corner/corner.qpp
python3 -m qpp.kernel modules/igusa/proof/walls.qpp -o QppIgusa/Walls.lean --module QppIgusa.Walls
python3 -m qpp.modfix corner                # the fixtures of corner, on its rows, in exact arithmetic
```

`qpp/README.md` lists the other commands of the language.

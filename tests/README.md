# The fixtures

`tests/fixtures/M` holds the fixtures of the module `M` (`lean/modules/M/M.qpp`): exact rational data for its rows, one
JSON file each, with the expected verdict. Every `fix` line of a module names one of its fixtures, and every fixture is
named by one; a cited statement has a fixture or a Mathlib theorem, so that a hypothesis that the proofs use is checked
not to be stated wrong. The checker evaluates each row in exact arithmetic (Python's integers and fractions), with no
enumeration of candidates: the fixtures whose check would enumerate are listed in `lean/modules/enumerations.toml` and
reported as not evaluated.

```
python3 tests/run.py
```

checks the module sources (`python3 -m qpp.modules check`: the modules they use, their vocabulary, the keys of their
rows, no hole, the closed list of primitives) and then the fixtures of every module (`python3 -m qpp.modfix M`), each
run in `lean/`. It ends by printing `ALL True` when every check passes. The verdict of a passing fixture is kept in
`lean/.memo/modfix` under the SHA-256 of its inputs (the fixture, the statement it is read on, its vocabulary and the
code of the checker), so that a fixture whose inputs did not change is not evaluated again; `MEMO=off` evaluates every
fixture.

`tests/fixtures/igusa` holds exact data of formed corners at small primes, for the items of `thm:igusa`
(`lean/modules/igusa/statement/igusa.qpp`): the polynomials, the numbers `S1`, `C1`, `U1` of their points over
`F_p`, and the first coefficients of the local Poincare series. The statement has no `fix` line, so `tests/run.py`
does not read them; they are kept as data.

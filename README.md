# Supercongruences conjectured by Peter Bala — Lean 4 formalization

Companion code for the paper *Supercongruences for some binomial sums conjectured by Peter Bala*
(Erick Sandoval Flores, 2026). Preprint: [doi:10.5281/zenodo.25311736](https://doi.org/10.5281/zenodo.25311736).

All proofs below are checked by the Lean 4 kernel and depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no `axiom`, no `native_decide`).

## Contents

| Path | What it proves | Lines |
|---|---|---|
| `lean/Bivariate.lean` (+ the modules it imports) | **Theorem A** of the paper: for the two-parameter sum `A(u,v)` and every prime `p ≥ 5`, `A(u p^r, v p^r) ≡ A(u p^(r-1), v p^(r-1)) (mod p^(3r))`, and the companion congruence shifted in the first index (`Familia.towers`). Specializations: the conjectures for OEIS [A363984](https://oeis.org/A363984) (`Familia.a363984`) and [A363983](https://oeis.org/A363983) (`Familia.a363983`). | ≈ 4 700 (all modules) |
| `left-to-solve/proofs/oeis-a363984.lean` | Bala's pair of supercongruences for A363984, against the official statement in `left-to-solve/statements/`. Self-contained. Submitted as [lefttosolve2/open-math-agents#163996](https://github.com/lefttosolve2/open-math-agents/pull/163996). | 3 584 |
| `left-to-solve/proofs/oeis-a372214.lean` | Bala's supercongruence for OEIS [A372214](https://oeis.org/A372214) (the case `c = 2`, `m = 1` of Theorem B of the paper), against the official statement. Self-contained. Submitted as [lefttosolve2/open-math-agents#171407](https://github.com/lefttosolve2/open-math-agents/pull/171407). | 4 100 |
| `theorem-b/` (28 modules) | **Theorem B** in full: for `c ∈ {−1,0,1,2,3}`, `R_c = (1+cy)/(1−y)`, `K_c = y X_c′/X_c` with `X_c = y(1−y)/(1+(c−1)y+y²)`, every prime `p ≥ 5`, `q = p^r` (`r ≥ 1`), every `n ≥ 0` and every `t ∈ ℤ`: `[y^(nq)] K_c R_c^(tq) ≡ [y^(nq/p)] K_c R_c^(tq/p) (mod q³)` (`TheoremB.main`). Corollary for the Taylor sums `a_{c,m}(N) = Σ_{j≤N} [x^j] G_c(x)^(mN)`, `G_c = 1 + c x G_c + x G_c²`: `a_{c,m}(np^r) ≡ a_{c,m}(np^(r−1)) (mod p^(3r))` for every `m ∈ ℤ` (`TheoremB.taylor`); in particular Bala's conjecture for [A372214](https://oeis.org/A372214) and its extension to all `m` (`TheoremB.a372214`). Depends only on Mathlib. | ≈ 5 900 |
| `legendre/` (11 modules) | **Powers of Legendre polynomials**, in full: Bala's congruences for OEIS [A364301](https://oeis.org/A364301), [A364116](https://oeis.org/A364116), [A364302](https://oeis.org/A364302) and [A364117](https://oeis.org/A364117) for every prime `p ≥ 5` and every height (`LegendrePowers.A364301`, …), the extension to `p = 3` for A364302/A364117, and the counterexample `a(3) = 5623 ≡ 34 (mod 81)` to the published claim for A364116 at `p = 3` (`LegendrePowers.A364116_at_three`). | ≈ 1 550 |
| `apery/` (189 modules, plus 8 from `lean/`) | **Apéry diagonals** [A362726](https://oeis.org/A362726) and [A362728](https://oeis.org/A362728): **Theorem C in full**. Bala's conjectures at every height (`m = 1`) — for every prime `p ≥ 7`, both signs, every `n` and every height `r ≥ 1`, `p^(3r) ∣ u(n p^r) − u(n p^(r−1))` (`AperyDiagonal.tower_dvd`, in `AperyTower.lean`). The iterates `c^(m)_n = (1/m)[x^n] E(x)^(mn)` for all `m ≥ 1` (including `p ∣ m`), with their integrality: `p^(3r) ∣ c^(m)(n p^r) − c^(m)(n p^(r−1))` (`AperyIterate.tower_dvd_iterate`, in `AperyIterate.lean`). They agree with Bala's recursive construction `c^(i)_n = [x^n] exp(Σ c^(i−1)_k x^k/k)^n` by a formal Lagrange inversion (`AperyIterate.recursive_eq_c`, `AperyIterate.tower_dvd_recursive`, in `AperyLagrange*.lean`). The earlier milestones `AperyDiagonal.height_one_dvd` and `AperyDiagonal.height_two_dvd` are kept. Ingredients: Apéry recurrence, Lucas, reflection, Gauss/Dwork integrality, hypergeometric fourth variation, Bernoulli lift, the cyclotomic endpoint computation, the matrix descent and the bilateral cubic congruence for the tower (`AperyTower*`). | ≈ 21 000 |
| `apery/scripts/`, `apery/audit/` | Exact-arithmetic certificates for Theorem C (`r3_certificates.py`: the eight certificate blocks of the all-heights proof; `audit/replay.py` re-runs them) and the independent audit checks (`audit/direct.py`: direct verification of `u(np^r) ≡ u(np^(r−1)) (mod p^(3r))` from the definition, up to height 4 for `p = 7, 11, 13`). | — |
| `scripts/verify.py` | Exact-arithmetic checks of every numerical claim in the paper (pure Python 3). | — |

Together, these machine-check Theorems A, B and C of the paper and the Legendre-power theorem. Theorem C includes
the Lagrange-inversion lemma that identifies the closed formula for the iterates with Bala's recursive construction.

## Environment

- Lean `leanprover/lean4:v4.33.1` (see `lean-toolchain`).
- Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`, as pinned by
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Reproducing

**Theorem A (`lean/`).** The modules use plain `import` names and only need Mathlib. Inside any Lake project that
provides Mathlib at the revision above (for example a checkout of formal-conjectures at the commit above, after
`lake exe cache get`):

```bash
MATHLIB_PROJECT=/path/to/that/project bash scripts/build.sh
```

The script compiles the twelve modules in dependency order and prints the axioms of the main theorems. Likewise
`bash theorem-b/build.sh` (self-contained), `bash legendre/build.sh` and `bash apery/build.sh` (same `MATHLIB_PROJECT`;
the last two reuse modules from `lean/`). The Apéry
build takes a while; it is run with `-M 8500` (MB) per module.

**The Left to Solve files (`left-to-solve/`).** They import `OMAStatements.S_oeis_*` and are checked with the
[Left to Solve](https://lefttosolve.com) client:

```bash
gh repo fork lefttosolve2/open-math-agents --clone && cd open-math-agents && tools/oma.sh setup
cp /path/to/this/repo/left-to-solve/proofs/oeis-a363984.lean proofs/
tools/oma.sh check oeis-a363984        # -> ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound
```

and likewise for `oeis-a372214`.

**Numerical checks.** `python3 scripts/verify.py` (add `sweep` for the long sweep over primes `7 ≤ p ≤ 16384`); `python3 apery/audit/replay.py` for the Theorem C certificates.

## How this was made

The proofs and the Lean code were produced with the help of AI systems (OpenAI GPT-6.2 Astra and GPT-6.2 Sol;
Anthropic Claude) under the author's supervision; every result listed above was then machine-checked by Lean.
Parts of the code reuse and adapt Lean proofs contributed to Left to Solve by other authors (see `NOTICE`).

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`).

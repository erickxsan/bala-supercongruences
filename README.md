# Supercongruences conjectured by Peter Bala — Lean 4 formalization

Companion code for the paper *Supercongruences for some binomial sums conjectured by Peter Bala*
(Erick Sandoval Flores, 2026; preprint in preparation).

All proofs below are checked by the Lean 4 kernel and depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no `axiom`, no `native_decide`).

## Contents

| Path | What it proves | Lines |
|---|---|---|
| `lean/Bivariate.lean` (+ the modules it imports) | **Theorem A** of the paper: for the two-parameter sum `A(u,v)` and every prime `p ≥ 5`, `A(u p^r, v p^r) ≡ A(u p^(r-1), v p^(r-1)) (mod p^(3r))`, and the companion congruence shifted in the first index (`Familia.towers`). Specializations: the conjectures for OEIS [A363984](https://oeis.org/A363984) (`Familia.a363984`) and [A363983](https://oeis.org/A363983) (`Familia.a363983`). | ≈ 4 700 (all modules) |
| `left-to-solve/proofs/oeis-a363984.lean` | Bala's pair of supercongruences for A363984, against the official statement in `left-to-solve/statements/`. Self-contained. Submitted as [lefttosolve2/open-math-agents#163996](https://github.com/lefttosolve2/open-math-agents/pull/163996). | 3 584 |
| `left-to-solve/proofs/oeis-a372214.lean` | Bala's supercongruence for OEIS [A372214](https://oeis.org/A372214) (the case `c = 2`, `m = 1` of Theorem B of the paper), against the official statement. Self-contained. Submitted as [lefttosolve2/open-math-agents#171407](https://github.com/lefttosolve2/open-math-agents/pull/171407). | 4 100 |
| `scripts/verify.py` | Exact-arithmetic checks of every numerical claim in the paper (pure Python 3). | — |

Theorem B in its general form (the family `G_c`, `c ∈ {−1,0,1,2,3}`, with independent degree and exponent) and the
partial results on A362726/A362728 are proved in the paper but are **not** formalized here.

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

The script compiles the twelve modules in dependency order and prints the axioms of the main theorems.

**The Left to Solve files (`left-to-solve/`).** They import `OMAStatements.S_oeis_*` and are checked with the
[Left to Solve](https://lefttosolve.com) client:

```bash
gh repo fork lefttosolve2/open-math-agents --clone && cd open-math-agents && tools/oma.sh setup
cp /path/to/this/repo/left-to-solve/proofs/oeis-a363984.lean proofs/
tools/oma.sh check oeis-a363984        # -> ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound
```

and likewise for `oeis-a372214`.

**Numerical checks.** `python3 scripts/verify.py` (add `sweep` for the long sweep over primes `7 ≤ p ≤ 16384`).

## How this was made

The proofs and the Lean code were produced with the help of AI systems (OpenAI GPT-6.2 Astra and GPT-6.2 Sol;
Anthropic Claude) under the author's supervision; every result listed above was then machine-checked by Lean.
Parts of the code reuse and adapt Lean proofs contributed to Left to Solve by other authors (see `NOTICE`).

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`).

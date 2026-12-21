# Outside-Lean Barriers (`WalrasianAllOrNothing`)

**Outside-Lean barriers: 0** (100% pure-kernel Lean 4 coverage).

All 8 compared declarations (6 principal theorems and 2 supporting corollaries, `C1`–`C8`,
covering all three theorem groups of the problem specification and Open 1 of Brânzei and
Filos-Ratsikas `arXiv:1712.08910v3`) are formalized unconditionally in pure-kernel Lean 4
(`v4.35.0` + targeted Mathlib imports) with zero external hypotheses, zero `sorry` outside
`Challenge.lean` Comparator stubs, zero `native_decide`, and Lean's standard three axioms
(`propext`, `Classical.choice`, `Quot.sound`) only; authoritative principal-vs.-corollary roles are recorded in `comparator-roles.json`.

## Scope Limits and Non-Claims

- **Joint optimality of `2 K (P - 1)`:** Theorem `C5` (`path_length_le_and_nash_termination`)
  establishes `L ≤ 2 K (P - 1)` as an unconditional upper bound on every strictly improving
  path and proves termination at a pure Nash equilibrium from every nonnegative starting profile;
  joint sharpness in `(K, P)` is not claimed.
- **Alternative tie-breaking rules:** The formalization models minimum envy-free All-or-Nothing
  pricing with fixed index priority (both literal `⌊B_i / p⌋` and supply-capped
  `min(m, ⌊B_i / p⌋)` tied requests via `capTie : Bool`). Alternative tie-breaking rules such as
  greedy partial-fill are outside this mechanism and outside the formalization.
- **Same-interval price drops:** The threshold-crossing bounds `U(a) ≤ P(a) - 1` and
  `D(a) ≤ P(a)` count strict crossings of threshold `a`; repeated price moves strictly inside
  a single open interval between consecutive true values can grow with the price grid size `K`.

## Primary Antecedents and Literature Scope (Not Lean Hypotheses)

None of the works below is assumed as an external hypothesis in any Lean theorem; every theorem
in `WalrasianAllOrNothing` is proved from scratch in pure-kernel Lean 4:

- **Simina Brânzei and Aris Filos-Ratsikas**, *Walrasian Dynamics in Multi-unit Markets*,
  Proceedings of the AAAI Conference on Artificial Intelligence (AAAI-19) **33**(01), 1812–1819,
  `arXiv:1712.08910v3`: originates the All-or-Nothing minimum envy-free pricing dynamics model
  (§§2, 5, Definition 7), establishes arbitrary-buyer single-step properties (Appendix C,
  Lemmas 3–6), proves convergence from arbitrary starting profiles for `n = 2` buyers, and poses
  convergence for arbitrary `n` as Open 1. Full text of `arXiv:1712.08910v3` checked directly.
- **Simina Brânzei, Aris Filos-Ratsikas, Peter Bro Miltersen, and Yulong Zeng**, *Walrasian
  Pricing in Multi-unit Auctions*, *Artificial Intelligence* **322** (2023), 103961
  (`arXiv:1602.08719v7`): predecessor work introducing static Mechanism All-or-Nothing for
  multi-unit auctions with budgets and motivating a discrete price domain (Lemmas 1 and 4).
  Sections 1–4 of `arXiv:1602.08719v7` checked directly.
- **Simina Brânzei, Nikhil R. Devanur, and Yuval Rabani**, *Proportional Dynamics in Exchange
  Economies*, Proc. 22nd ACM Conference on Economics and Computation (EC '21), 2021, pp. 180–201,
  `https://doi.org/10.1145/3465456.3467644`: forward-citing work studying proportional response
  dynamics in exchange economies rather than All-or-Nothing pricing dynamics. Bibliographic
  metadata verified via Crossref and Google Scholar; full text not read.
- **Evangelos Markakis, Apostolos Ntokos, and Orestis Telelis**, *On Envy-Free Revenue
  Approximation for Combinatorial Buyers with Budgets*, *Theory of Computing Systems* 64 (2020),
  1338–1361, `https://doi.org/10.1007/s00224-020-09984-7`: forward-citing work studying static
  revenue-maximizing envy-free pricing approximation rather than All-or-Nothing best-response
  dynamics. Bibliographic metadata verified via Crossref, DBLP, and Google Scholar; full text not read.

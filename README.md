# How often can the price cross a buyer’s value? (Lean 4)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

Pure-kernel Lean 4 (`v4.35.0` + targeted Mathlib imports) formalization establishing sharp
simultaneous price-crossing bounds, finite-time pure Nash equilibrium convergence (resolving
Open 1 of Brânzei and Filos-Ratsikas, `arXiv:1712.08910v3`), a simultaneous two-bid
integer-market tightness construction, and the exact asymptotic order of maximum buyer-weighted
downward crossings `F(n, d)` for minimum envy-free All-or-Nothing dynamics in multi-unit
markets with budgeted buyers.

`Solution.lean` and the audited library modules under `WalrasianAllOrNothing/` prove all `8`
compared declarations (`6` principal theorems and `2` supporting corollaries, `C1`–`C8`) with `0 sorry`, `0 native_decide`, `0` external hypotheses, and
only Lean's three standard axioms `{propext, Quot.sound, Classical.choice}`. This package's
entry in the Palomar registry (version 1, registered on December 24, 2026) names the `8` compared
theorems and records the verification run on `Challenge.lean` and `Solution.lean`;
`Challenge.lean` intentionally holds the standalone
theorem specifications with `sorry` placeholders by design of the Comparator interface.

## Main Results (`6` Principal Theorems and `2` Supporting Corollaries; `8/8` Compared Declarations)

1. **Strict Best-Response & Entry/Exit Dichotomy (`Mechanism.lean`, `C1`):**
   - `strictImprove_is_strictBestResponse`: Under any valid market (`n ≥ 1`, `m ≥ 1`, `δ > 0`,
     `B_i > 0`, `v_i ≥ 0`, and either literal `⌊B_i / p⌋` or capped `min(m, ⌊B_i / p⌋)` tied
     requests), every strictly profitable unilateral bid change is a strict best response over
     all nonnegative real bids and is either a profitable entry (`0 → > 0`, `q < v_i`) or a
     loss-escaping exit (`> 0 → 0`, `v_i < p`).
2. **Simultaneous Per-Threshold and Buyer-Weighted Crossing Bounds (`Crossings.lean`, `C2`–`C3`):**
   - `threshold_crossings_le`: For every real threshold `a`, `U(a) + 1 ≤ P(a)` and
     `D(a) ≤ P(a)` where `P(a) = ∏_{v > a} (1 + n_v)`.
   - `total_crossings_le`: Buyer-weighted total crossings satisfy `C + 1 ≤ P` and
     `(∑_i U(v_i)) + n + 1 ≤ P` where `P = ∏_v (1 + n_v)`.
3. **Per-Buyer Monotone Runs, Path-Length Bound, and Nash Convergence (`PathBound.lean`, `C4`–`C5`):**
   - `buyer_runs_le`: Every buyer `i` executes at most `P(v_i)` maximal runs of bid increases
     and at most `P(v_i)` maximal runs of bid decreases in the subsequence of its own moves.
   - `path_length_le_and_nash_termination`: Every improving path has length at most
     `2 K (P - 1)` where `K = min {k ≥ 1 : ∑_i d_i(k δ) ≤ m}` (`1 ≤ K`, `2 ≤ P`), and every
     nonnegative starting profile reaches a pure Nash equilibrium in at most `2 K (P - 1)` moves.
4. **Simultaneous Two-Bid Integer-Market Tightness (`Tightness.lean`, `C6`):**
   - `simultaneous_sharpness_construction`: For every `d = d' + 1 ≥ 1`, positive upper-tier
     counts `counts : Fin d' → ℕ`, `b ≥ 1`, and either `capTie : Bool`, an explicit unit-tick
     integer market with `n₁ = b + 3 + ∑ counts` and `n = n₁ + ∑ counts` has a tie-free
     two-bid improvement path simultaneously attaining `U(t_j) + 1 = P(t_j)` and
     `D(t_j) = P(t_j)` at every true value `t_j`, both total bounds, and `decRunCount = P(v_i)`
     for every buyer above `t_1` and at least `b` lowest-tier buyers.
5. **Existence, AM-GM Upper Bound, and Asymptotic Order of `F(n, d)` (`Asymptotics.lean`, `C7`–`C8`):**
   - `maxDownwardCrossings_amgm_upper`: For `1 ≤ d ≤ n`, the maximum `F(n, d)` is attained and
     satisfies `1 + F(n, d) ≤ (1 + n / d)^d`.
   - `maxDownwardCrossings_asymptotic_lower`: For `n ≥ 8` and `1 ≤ d ≤ n`, an `(n + 1)`-scaled
     subgroup-splitting integer market with two bids and no ties achieves
     `(1 + k)^r ≤ 1 + C ≤ 1 + F(n, d)` (`r = min(d, ⌊n / 4⌋)`, `k = ⌊n / (4 r)⌋`), giving
     uniform `(d / 64) log(1 + n / d) ≤ log(1 + F(n, d)) ≤ d log(1 + n / d)` and fixed-`d`
     `(n / (8 d))^d ≤ 1 + F(n, d) ≤ (2 n / d)^d` for all `n ≥ 8 d`.

## Definition Domain Conventions

The Lean specifications in `Challenge.lean` follow these explicit domain conventions:

1. **Unrestricted nonnegative real bids (`NonnegBids`):** Bids `s_i ≥ 0` range over `ℝ` (including
   overbidding `s_i > v_i`). `C1` proves optimality over all `b ≥ 0`. So for any set
   of permitted nonnegative bids (for example the multiples of a common input tick `ε > 0`),
   every strict improvement whose new bid lies in the set is a best response within the set.
2. **Budget affordability built into `aonUtility`:** In the All-or-Nothing mechanism on valid
   markets (`B_i > 0`, `p = k δ > 0`), `aonAlloc M s i ≤ ⌊B_i / p⌋`, so every mechanism outcome
   satisfies `p · x_i ≤ B_i` automatically (`aonAlloc_affordable` in `Mechanism.lean`). Thus
   `aonUtility M s i = (M.value i - aonPrice M s) * (aonAlloc M s i : ℝ)` agrees identically with
   the informal budget-constrained utility on all outcomes produced by the mechanism.
3. **Totalized `Nat.sInf` / `Nat.sSup` (`minEFIndex`, `maxGridIndex`, `maxDownwardCrossings`):**
   On invalid markets or out-of-range `(n, d)` where the underlying set may be empty or
   unbounded, `sInf`/`sSup` on `ℕ` defaults to `0` in Mathlib. All compared theorems guard these
   definitions with explicit validity hypotheses (`ValidMarket M` for `C1`–`C5`; `1 ≤ d ≤ n` for
   `C7`; `8 ≤ n ∧ 1 ≤ d ≤ n` for `C8`), under which non-emptiness and boundedness are proved in
   kernel (`minEFIndex_spec`, `maxGridIndex_spec`, `maxDownwardCrossings_amgm_upper`).
4. **Both All-or-Nothing tie-request conventions (`capTie : Bool`):** `Market.capTie = false`
   selects the literal request `⌊B_i / p⌋` and `Market.capTie = true` selects the supply-capped
   request `min(m, ⌊B_i / p⌋)`; `C1`–`C6` hold uniformly for both modes.
5. **Natural-number subtraction avoidance (`+ 1` form):** To avoid truncated `ℕ` subtraction,
   `C2`, `C3`, and `C6` express `U(a) ≤ P(a) - 1`, `C ≤ P - 1`, and `∑_i U(v_i) ≤ P - 1 - n` in
   equivalent additive form (`U(a) + 1 ≤ P(a)`, `C + 1 ≤ P`, `∑_i U(v_i) + n + 1 ≤ P`), while
   `C5` explicitly proves `2 ≤ totalProd M` alongside `L ≤ 2 * maxGridIndex M * (totalProd M - 1)`.

## Verification

- `lake build WalrasianAllOrNothing Challenge Solution WalrasianAllOrNothing.Sanity`
- `lake env lean WalrasianAllOrNothing/Verify.lean` (audits `134` explicitly listed `#check` /
  `#print axioms` queries covering all `8` compared theorems plus `126` supporting lemmas)
- `WalrasianAllOrNothing/Sanity.lean` tests all `33` public definitions in `Challenge.lean`
  (affirmative and negative) and provides `8` kernel-checked non-vacuity witnesses for `C1`–`C8`.
- `WalrasianAllOrNothing/BARRIERS.md` records scope boundaries (`0` outside-Lean barriers).

## Prior Work and Antecedents

- **Simina Brânzei and Aris Filos-Ratsikas**, *"Walrasian Dynamics in Multi-unit Markets"* (`https://doi.org/10.1609/aaai.v33i01.33011812`, `arXiv:1712.08910v3`, Proc. AAAI-19 33(01), 1812–1819) — Formulates the All-or-Nothing minimum envy-free pricing dynamics model (§§2, 5, Definition 7), proves convergence for `n = 2` buyers from arbitrary starting profiles (Theorem 5.2), and leaves convergence for arbitrary `n` as Open 1. Its Lemmas 3–6 (Appendix C) hold for any number of buyers: a buyer with utility at least 0 cannot gain by lowering the price (3), a buyer with positive utility already best-responds (4), a buyer with negative utility best-responds only by reaching utility 0 (5), and so a strictly improving best-response move is either such an exit, which does not raise the price, or an entry from utility 0 to positive utility, which does not lower it (6). `strictImprove_is_strictBestResponse` (`C1`) reproves this division into entries and exits with its price directions, adds the order of the bids and prices, and shows that every strictly improving bid is already a best response among all nonnegative bids. The bounds for any number of buyers in `C2`–`C5`, termination included, are not in that work. Full text of `arXiv:1712.08910v3` checked directly.
- **Simina Brânzei, Aris Filos-Ratsikas, Peter Bro Miltersen, and Yulong Zeng**, *"Walrasian Pricing in Multi-unit Auctions"* (`https://doi.org/10.1016/j.artint.2023.103961`, *Artificial Intelligence* 322 (2023), 103961, `arXiv:1602.08719v7`) — Introduces static Mechanism All-or-Nothing for multi-unit auctions with budgeted buyers and motivates the discrete price domain (Lemma 4). Sections 1–4 of `arXiv:1602.08719v7` checked directly.
- **Simina Brânzei, Nikhil R. Devanur, and Yuval Rabani**, *"Proportional Dynamics in Exchange Economies"* (`https://doi.org/10.1145/3465456.3467644`, Proc. 22nd ACM Conf. Economics and Computation (EC '21), 2021, pp. 180–201) — Forward-citing paper studying proportional response dynamics in exchange economies. Bibliographic metadata verified via Crossref and Google Scholar; full text not read.
- **Evangelos Markakis, Apostolos Ntokos, and Orestis Telelis**, *"On Envy-Free Revenue Approximation for Combinatorial Buyers with Budgets"* (`https://doi.org/10.1007/s00224-020-09984-7`, *Theory of Computing Systems* 64 (2020), 1338–1361) — Forward-citing paper studying static envy-free revenue approximation for combinatorial budgeted buyers. Bibliographic metadata verified via Crossref, DBLP, and Google Scholar; full text not read.
- **Venkatesan Guruswami, Jason D. Hartline, Anna R. Karlin, David Kempe, Claire Kenyon, and Frank McSherry**, *"On Profit-Maximizing Envy-Free Pricing"* (Proc. 16th Annual ACM-SIAM SODA, 2005, pp. 1164–1173) — Foundational envy-free item-pricing formulation. Verified from bibliographic metadata and secondary citations; full text not read.
- **Shahar Dobzinski, Ron Lavi, and Noam Nisan**, *"Multi-unit Auctions with Budget Limits"* (`https://doi.org/10.1016/j.geb.2011.08.003`, *Games and Economic Behavior* 74(2) (2012), 486–503) — Foundational multi-unit auctions with budget-constrained buyers. Verified from bibliographic metadata and secondary citations; full text not read.
- **Michal Feldman, Amos Fiat, Stefano Leonardi, and Piotr Sankowski**, *"Revenue Maximizing Envy-Free Multi-unit Auctions with Budgets"* (`https://doi.org/10.1145/2229012.2229052`, Proc. EC '12, 2012, pp. 532–549) — Envy-free multi-unit pricing with budgets. Verified from bibliographic metadata and secondary citations; full text not read.
- **Dov Monderer and Lloyd S. Shapley**, *"Potential Games"* (`https://doi.org/10.1006/game.1996.0044`, *Games and Economic Behavior* 14(1) (1996), 124–143) — Classical potential-game finite improvement property, contrasting with our phase-monotone threshold-crossing method. Verified from bibliographic metadata and secondary citations; full text not read.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WalrasianAllOrNothing

open Classical

/-- A multi-unit market with `n` buyers, `supply` identical indivisible units, positive price
    tick `tick`, public budgets `budget`, true unit values `value`, and tie-request mode
    `capTie` (`false` for literal `⌊B_i / p⌋`, `true` for capped `min(m, ⌊B_i / p⌋)`). -/
structure Market (n : ℕ) where
  supply : ℕ
  tick : ℝ
  budget : Fin n → ℝ
  value : Fin n → ℝ
  capTie : Bool

/-- Market validity hypotheses: positive buyer count, positive supply, positive price tick,
    strictly positive budgets, and nonnegative true unit values. -/
def ValidMarket {n : ℕ} (M : Market n) : Prop :=
  0 < n ∧ 0 < M.supply ∧ 0 < M.tick ∧
  (∀ i : Fin n, 0 < M.budget i) ∧
  (∀ i : Fin n, 0 ≤ M.value i)

/-- Every buyer submits a nonnegative real bid. -/
def NonnegBids {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ s i

/-- The `k`-th positive price tick `k · δ`. -/
def gridPrice {n : ℕ} (M : Market n) (k : ℕ) : ℝ :=
  (k : ℝ) * M.tick

/-- Uncapped affordable quantity `⌊B / p⌋₊` (exact integer floor for `B > 0`, `p > 0`). -/
noncomputable def rawDemand (B p : ℝ) : ℕ :=
  Nat.floor (B / p)

/-- Buyer `i`'s supply-capped demand `d_i(p) = min(m, ⌊B_i / p⌋₊)` at price `p`. -/
noncomputable def demand {n : ℕ} (M : Market n) (i : Fin n) (p : ℝ) : ℕ :=
  min M.supply (rawDemand (M.budget i) p)

/-- Buyer `i`'s All-or-Nothing tied request: capped `d_i(p)` if `capTie = true`, or
    literal `⌊B_i / p⌋₊` if `capTie = false`. -/
noncomputable def tieRequest {n : ℕ} (M : Market n) (i : Fin n) (p : ℝ) : ℕ :=
  if M.capTie then demand M i p else rawDemand (M.budget i) p

/-- A price `p` is envy-free for bid profile `s` if some selection granting `d_i(p)` to
    above-price bidders, `0` to below-price bidders, and at most `d_i(p)` to tied bidders
    totals at most `M.supply`. -/
def IsEnvyFreePrice {n : ℕ} (M : Market n) (s : Fin n → ℝ) (p : ℝ) : Prop :=
  ∃ x : Fin n → ℕ,
    (∀ i : Fin n, p < s i → x i = demand M i p) ∧
    (∀ i : Fin n, s i < p → x i = 0) ∧
    (∀ i : Fin n, s i = p → x i ≤ demand M i p) ∧
    (∑ i : Fin n, x i) ≤ M.supply

/-- The least positive price index `k ≥ 1` whose grid price `k · δ` is envy-free for `s`. -/
noncomputable def minEFIndex {n : ℕ} (M : Market n) (s : Fin n → ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ IsEnvyFreePrice M s (gridPrice M k)}

/-- The minimum envy-free All-or-Nothing price for bid profile `s`. -/
noncomputable def aonPrice {n : ℕ} (M : Market n) (s : Fin n → ℝ) : ℝ :=
  gridPrice M (minEFIndex M s)

/-- The least positive price index `K ≥ 1` at which all buyers' capped demands fit together. -/
noncomputable def maxGridIndex {n : ℕ} (M : Market n) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ (∑ i : Fin n, demand M i (gridPrice M k)) ≤ M.supply}

/-- Deterministic index-order tie scan after filling above-price demands at price `p`:
    visits tied buyers `0, 1, ..., j - 1` in order, granting `tieRequest` if it fits in
    remaining supply and skipping otherwise. -/
noncomputable def scanTies {n : ℕ} (M : Market n) (s : Fin n → ℝ) (p : ℝ) :
    ℕ → ℕ × (Fin n → ℕ)
  | 0 =>
      let base : Fin n → ℕ := fun i => if p < s i then demand M i p else 0
      (M.supply - ∑ i : Fin n, base i, base)
  | j + 1 =>
      let prev := scanTies M s p j
      if h : j < n then
        let idx : Fin n := ⟨j, h⟩
        if s idx = p then
          let req := tieRequest M idx p
          if req ≤ prev.1 then
            (prev.1 - req, Function.update prev.2 idx req)
          else prev
        else prev
      else prev

/-- The deterministic All-or-Nothing allocation at the minimum envy-free price. -/
noncomputable def aonAlloc {n : ℕ} (M : Market n) (s : Fin n → ℝ) : Fin n → ℕ :=
  (scanTies M s (aonPrice M s) n).2

/-- Buyer `i`'s true utility `(v_i - p) x_i` under the All-or-Nothing outcome (every
    All-or-Nothing allocation is automatically within budget). -/
noncomputable def aonUtility {n : ℕ} (M : Market n) (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  (M.value i - aonPrice M s) * (aonAlloc M s i : ℝ)

/-- Unilateral bid change by buyer `i` from `s` to `s'` that strictly increases `i`'s utility. -/
def IsStrictImproveStep {n : ℕ} (M : Market n) (s s' : Fin n → ℝ) (i : Fin n) : Prop :=
  NonnegBids s ∧ NonnegBids s' ∧
  (∀ j : Fin n, j ≠ i → s' j = s j) ∧
  aonUtility M s i < aonUtility M s' i

/-- Strict improvement step that also maximizes `i`'s utility over all nonnegative real bids. -/
def IsStrictBestResponseStep {n : ℕ} (M : Market n) (s s' : Fin n → ℝ) (i : Fin n) : Prop :=
  IsStrictImproveStep M s s' i ∧
  ∀ b : ℝ, 0 ≤ b → aonUtility M (Function.update s i b) i ≤ aonUtility M s' i

/-- A nonnegative bid profile where no buyer can strictly increase utility via any nonnegative bid. -/
def IsPureNashEquilibrium {n : ℕ} (M : Market n) (s : Fin n → ℝ) : Prop :=
  NonnegBids s ∧
  ∀ (i : Fin n) (b : ℝ), 0 ≤ b → aonUtility M (Function.update s i b) i ≤ aonUtility M s i

/-- A finite path of `L` unilateral strict-improvement moves starting from a nonnegative profile. -/
def IsImprovePath {n L : ℕ} (M : Market n)
    (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n) : Prop :=
  NonnegBids (states 0) ∧
  ∀ t : Fin L, IsStrictImproveStep M (states t.castSucc) (states t.succ) (movers t)

/-- Finite set of distinct true unit values present in market `M`. -/
noncomputable def valueSet {n : ℕ} (M : Market n) : Finset ℝ :=
  Finset.univ.image M.value

/-- Number of buyers in `M` having true unit value `v`. -/
noncomputable def valueMult {n : ℕ} (M : Market n) (v : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => M.value i = v)).card

/-- Product `P(a) = ∏_{v ∈ valueSet M, v > a} (1 + n_v)` (empty product equals `1`). -/
noncomputable def tierProd {n : ℕ} (M : Market n) (a : ℝ) : ℕ :=
  ∏ v ∈ (valueSet M).filter (fun v => a < v), (1 + valueMult M v)

/-- Full product `P = ∏_{v ∈ valueSet M} (1 + n_v)`. -/
noncomputable def totalProd {n : ℕ} (M : Market n) : ℕ :=
  ∏ v ∈ valueSet M, (1 + valueMult M v)

/-- Number of steps `t` along `states` crossing threshold `a` upward (`p ≤ a < q`). -/
noncomputable def upCrossings {n L : ℕ} (M : Market n)
    (states : Fin (L + 1) → Fin n → ℝ) (a : ℝ) : ℕ :=
  (Finset.univ.filter fun t : Fin L =>
    aonPrice M (states t.castSucc) ≤ a ∧ a < aonPrice M (states t.succ)).card

/-- Number of steps `t` along `states` crossing threshold `a` downward (`q ≤ a < p`). -/
noncomputable def downCrossings {n L : ℕ} (M : Market n)
    (states : Fin (L + 1) → Fin n → ℝ) (a : ℝ) : ℕ :=
  (Finset.univ.filter fun t : Fin L =>
    aonPrice M (states t.succ) ≤ a ∧ a < aonPrice M (states t.castSucc)).card

/-- Buyer-weighted total downward crossings `C = ∑_i D(v_i)`. -/
noncomputable def totalDownCrossings {n L : ℕ} (M : Market n)
    (states : Fin (L + 1) → Fin n → ℝ) : ℕ :=
  ∑ i : Fin n, downCrossings M states (M.value i)

/-- Buyer-weighted total upward crossings `∑_i U(v_i)`. -/
noncomputable def totalUpCrossings {n L : ℕ} (M : Market n)
    (states : Fin (L + 1) → Fin n → ℝ) : ℕ :=
  ∑ i : Fin n, upCrossings M states (M.value i)

/-- Number of maximal runs of bid increases in the subsequence of buyer `i`'s own moves. -/
noncomputable def incRunCount {n L : ℕ}
    (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin L =>
    movers t = i ∧
    states t.castSucc i < states t.succ i ∧
    ∀ t' : Fin L, t' < t → movers t' = i →
      (∀ t'' : Fin L, t' < t'' → t'' < t → movers t'' ≠ i) →
      states t'.succ i < states t'.castSucc i).card

/-- Number of maximal runs of bid decreases in the subsequence of buyer `i`'s own moves. -/
noncomputable def decRunCount {n L : ℕ}
    (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin L =>
    movers t = i ∧
    states t.succ i < states t.castSucc i ∧
    ∀ t' : Fin L, t' < t → movers t' = i →
      (∀ t'' : Fin L, t' < t'' → t'' < t → movers t'' ≠ i) →
      states t'.castSucc i < states t'.succ i).card

/-- A market with unit price tick `δ = 1`, integer budgets, and integer true values. -/
def IsUnitTickIntMarket {n : ℕ} (M : Market n) : Prop :=
  M.tick = 1 ∧
  (∃ B : Fin n → ℕ, ∀ i : Fin n, M.budget i = (B i : ℝ)) ∧
  (∃ V : Fin n → ℕ, ∀ i : Fin n, M.value i = (V i : ℝ))

/-- Every bid on the path takes one of two fixed integer values `lo < hi`. -/
def UsesTwoIntBids {n L : ℕ} (states : Fin (L + 1) → Fin n → ℝ) : Prop :=
  ∃ lo hi : ℕ, lo < hi ∧
    ∀ (r : Fin (L + 1)) (i : Fin n), states r i = (lo : ℝ) ∨ states r i = (hi : ℝ)

/-- No buyer's bid equals the market price at any state along the path. -/
def NoTiesOnPath {n L : ℕ} (M : Market n) (states : Fin (L + 1) → Fin n → ℝ) : Prop :=
  ∀ (r : Fin (L + 1)) (i : Fin n), states r i ≠ aonPrice M (states r)

/-- Predicate that total buyer-weighted downward crossing count `c` is attained by some valid
    `n`-buyer market with `d` distinct true values and some valid improvement path. -/
def IsAttainableDownCount (n d c : ℕ) : Prop :=
  ∃ (M : Market n) (L : ℕ) (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n),
    ValidMarket M ∧ (valueSet M).card = d ∧ IsImprovePath M states movers ∧
    totalDownCrossings M states = c

/-- Maximum attainable total downward crossing count `F(n, d)` for `n` buyers and `d` distinct
    true values. -/
noncomputable def maxDownwardCrossings (n d : ℕ) : ℕ :=
  sSup {c : ℕ | IsAttainableDownCount n d c}

end WalrasianAllOrNothing

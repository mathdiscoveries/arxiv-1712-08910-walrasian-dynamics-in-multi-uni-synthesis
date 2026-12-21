module

public import WalrasianAllOrNothing.PathBound
import Mathlib.Data.List.Basic

@[expose] public section

namespace WalrasianAllOrNothing

open Classical

/-!
# Additive Integer-Weight Markets and Simultaneous Tightness Construction

Sections 4 and 5 of the proof:
1. Unit-tick integer markets with positive integer weights `weights : Fin n → ℕ`,
   supply `m = n * T + 1` (`T = ∑ weights`), budgets `B_i = m * weights i`, and two bids
   `lo = 1`, `hi = T + 1`. Whenever at least two buyers are active, the minimum envy-free
   All-or-Nothing price is exactly the sum of active weights `W`, no buyer is tied at `W`,
   and precisely the active buyers win.
2. Explicit recursive two-bid construction realizing `C6` simultaneously at every tier
   for all `d' ≥ 0`, positive upper-tier counts `counts : Fin d' → ℕ`, `b ≥ 1`, and either
   `capTie : Bool`.
-/

/-- Total weight of all buyers. -/
def totalWeight {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, w i

/-- Total weight of currently active buyers. -/
def activeWeight {n : ℕ} (w : Fin n → ℕ) (on : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if on i then w i else 0

/-- Two-bid profile associated to an active mask `on` (`hi = T + 1` if active, `lo = 1` if inactive). -/
def activeBid {n : ℕ} (w : Fin n → ℕ) (on : Fin n → Bool) : Fin n → ℝ :=
  fun i => if on i then ((totalWeight w + 1 : ℕ) : ℝ) else (1 : ℝ)

/-- Unit-tick integer market with additive active-weight prices (`m = n * T + 1`, `B_i = m * w_i`). -/
def weightMarket {n : ℕ} (w : Fin n → ℕ) (val : Fin n → ℕ) (capTie : Bool) : Market n where
  supply := n * totalWeight w + 1
  tick := 1
  budget := fun i => (((n * totalWeight w + 1) * w i : ℕ) : ℝ)
  value := fun i => (val i : ℝ)
  capTie := capTie

lemma weightMarket_valid {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) (hw : ∀ i, 1 ≤ w i)
    (val : Fin n → ℕ) (capTie : Bool) :
    ValidMarket (weightMarket w val capTie) := by
  refine ⟨hn, Nat.succ_pos _, one_pos, fun i => ?_, fun i => Nat.cast_nonneg _⟩
  have hm : 0 < (n * totalWeight w + 1) * w i := Nat.mul_pos (Nat.succ_pos _) (hw i)
  unfold weightMarket; dsimp only
  exact_mod_cast hm

lemma weightMarket_isUnitTickInt {n : ℕ} (w : Fin n → ℕ) (val : Fin n → ℕ) (capTie : Bool) :
    IsUnitTickIntMarket (weightMarket w val capTie) :=
  ⟨rfl, ⟨fun i => (n * totalWeight w + 1) * w i, fun _ => rfl⟩, ⟨val, fun _ => rfl⟩⟩

lemma activeBid_nonneg {n : ℕ} (w : Fin n → ℕ) (on : Fin n → Bool) :
    NonnegBids (activeBid w on) := by
  intro i
  unfold activeBid
  split_ifs <;> positivity

lemma activeWeight_le_total {n : ℕ} (w : Fin n → ℕ) (on : Fin n → Bool) :
    activeWeight w on ≤ totalWeight w := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> simp

lemma two_le_activeWeight {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {on : Fin n → Bool}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (h1 : on i₁ = true) (h2 : on i₂ = true) :
    2 ≤ activeWeight w on := by
  unfold activeWeight
  have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => if on i then w i else 0) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hle
  simp only [h1, h2, ↓reduceIte] at hle
  have := hw i₁; have := hw i₂
  omega

lemma weight_lt_activeWeight_of_two_active {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {on : Fin n → Bool} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (h1 : on i₁ = true) (h2 : on i₂ = true)
    (i : Fin n) (hi : on i = true) :
    w i + 1 ≤ activeWeight w on := by
  have hex : ∃ j : Fin n, j ≠ i ∧ on j = true := by
    by_cases h : i = i₁
    · exact ⟨i₂, h ▸ hne.symm, h2⟩
    · exact ⟨i₁, Ne.symm h, h1⟩
  obtain ⟨j, hji, hj⟩ := hex
  unfold activeWeight
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => if on k then w k else 0) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hji.symm] at hle
  simp only [hi, hj, ↓reduceIte] at hle
  have := hw j
  omega

lemma rawDemand_nat_div (a k : ℕ) (hk : 0 < k) :
    rawDemand (a : ℝ) (k : ℝ) = a / k := by
  unfold rawDemand
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) (le_of_lt hk'))]
  constructor
  · rw [le_div_iff₀ hk']
    exact_mod_cast Nat.div_mul_le_self a k
  · rw [div_lt_iff₀ hk']
    have hlt : a < (a / k + 1) * k := by
      have := Nat.lt_div_mul_add hk (a := a)
      linarith [Nat.add_mul (a / k) 1 k]
    exact_mod_cast hlt

/-- Section 4 core theorem: in a `weightMarket` with at least two active buyers, the minimum
    envy-free price is `activeWeight w on`, there are no ties at the price, and active buyers
    are precisely the winners. -/
lemma weightMarket_outcome {n : ℕ} (hn : 0 < n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (val : Fin n → ℕ) (capTie : Bool) {on : Fin n → Bool}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (h1 : on i₁ = true) (h2 : on i₂ = true) :
    let M := weightMarket w val capTie
    let s := activeBid w on
    let W := activeWeight w on
    minEFIndex M s = W ∧
    aonPrice M s = (W : ℝ) ∧
    (∀ i : Fin n, s i ≠ aonPrice M s) ∧
    (∀ i : Fin n, on i = true → 0 < aonAlloc M s i) ∧
    (∀ i : Fin n, on i = false → aonAlloc M s i = 0) := by
  intro M s W
  have hM := weightMarket_valid hn w hw val capTie
  have hW2 : 2 ≤ W := two_le_activeWeight hw hne h1 h2
  have hWT : W ≤ totalWeight w := activeWeight_le_total w on
  have hWpos : 0 < W := by omega
  let m := n * totalWeight w + 1
  have hgt_iff : ∀ (k : ℕ), 1 ≤ k → k ≤ W → ∀ i : Fin n,
      (gridPrice M k < s i ↔ on i = true) := by
    intro k hk1 hkW i
    have hgk : gridPrice M k = (k : ℝ) := by simp [gridPrice, M, weightMarket]
    rw [hgk]
    unfold s activeBid
    cases hon : on i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      exact ⟨fun h => by linarith, False.elim⟩
    · simp only [↓reduceIte]
      have hlt : (k : ℝ) < ((totalWeight w + 1 : ℕ) : ℝ) := by exact_mod_cast (show k < totalWeight w + 1 by omega)
      exact ⟨fun _ => trivial, fun _ => hlt⟩
  -- 1. Feasibility at k = W.
  have hefW : IsEnvyFreePrice M s (gridPrice M W) := by
    rw [isEnvyFreePrice_iff]
    have hsum_le : ∑ i : Fin n, (if gridPrice M W < s i then demand M i (gridPrice M W) else 0) ≤ m := by
      have hmul : W * ∑ i : Fin n, (if gridPrice M W < s i then demand M i (gridPrice M W) else 0) ≤ W * m := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin n, W * (if gridPrice M W < s i then demand M i (gridPrice M W) else 0)
            ≤ ∑ i : Fin n, (if on i then m * w i else 0) := by
              refine Finset.sum_le_sum fun i _ => ?_
              simp only [hgt_iff W (by omega) (le_refl W) i]
              split_ifs with hon
              · have hd_le : demand M i (gridPrice M W) ≤ (m * w i) / W := by
                  calc demand M i (gridPrice M W) ≤ rawDemand (M.budget i) (gridPrice M W) := demand_le_raw _ _ _
                    _ = (m * w i) / W := by
                      have : gridPrice M W = (W : ℝ) := by simp [gridPrice, M, weightMarket]
                      rw [this]
                      exact rawDemand_nat_div (m * w i) W hWpos
                calc W * demand M i (gridPrice M W) ≤ W * ((m * w i) / W) := Nat.mul_le_mul_left W hd_le
                  _ ≤ m * w i := Nat.mul_div_le (m * w i) W
              · simp
          _ = m * W := by
              have : ∀ i : Fin n, (if on i then m * w i else 0) = m * (if on i then w i else 0) := fun i => by
                split_ifs <;> ring
              simp_rw [this, ← Finset.mul_sum]
              rfl
          _ = W * m := Nat.mul_comm m W
      exact Nat.le_of_mul_le_mul_left hmul hWpos
    exact hsum_le
  -- 2. Infeasibility at any 1 ≤ k ≤ W - 1.
  have hnot_lt : ∀ k : ℕ, 1 ≤ k → k < W → ¬ IsEnvyFreePrice M s (gridPrice M k) := by
    intro k hk1 hkW hef
    rw [isEnvyFreePrice_iff] at hef
    let r := W - 1
    have hr1 : 1 ≤ r := by omega
    have hrpos : 0 < r := by omega
    have hkr : k ≤ r := by omega
    have hrW : r ≤ W := by omega
    -- Monotonicity from k to r: mandatory sum at r ≤ mandatory sum at k ≤ m.
    have hsum_r : ∑ i : Fin n, (if on i then demand M i (gridPrice M r) else 0) ≤ m := by
      refine le_trans ?_ hef
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [hgt_iff k hk1 (le_of_lt hkW) i]
      split_ifs with hon
      · exact demand_antitone hM i (gridPrice_pos hM hk1) (gridPrice_mono hM hkr)
      · exact Nat.zero_le _
    -- For every active i, w i ≤ r, so (m * w i) / r ≤ m, hence demand = (m * w i) / r.
    have hd_eq : ∀ i : Fin n, on i = true → demand M i (gridPrice M r) = (m * w i) / r := by
      intro i hon
      have hw_le_r : w i ≤ r := by
        have := weight_lt_activeWeight_of_two_active hw hne h1 h2 i hon
        omega
      have hraw : rawDemand (M.budget i) (gridPrice M r) = (m * w i) / r := by
        have : gridPrice M r = (r : ℝ) := by simp [gridPrice, M, weightMarket]
        rw [this]
        exact rawDemand_nat_div (m * w i) r hrpos
      have hdiv_le : (m * w i) / r ≤ m := by
        exact (Nat.div_le_iff_le_mul_add_pred hrpos).mpr (by nlinarith)
      unfold demand
      rw [hraw]
      exact min_eq_right hdiv_le
    -- Strict sum inequality in ℕ: r * ∑ d_i + r * n > m * r + m.
    have hstrict : m * W < ∑ i : Fin n, (if on i then r * (demand M i (gridPrice M r) + 1) else 0) := by
      have hMW : m * W = ∑ i : Fin n, (if on i then m * w i else 0) := by
        have : ∀ i : Fin n, (if on i then m * w i else 0) = m * (if on i then w i else 0) := fun i => by
          split_ifs <;> ring
        simp_rw [this, ← Finset.mul_sum]; rfl
      rw [hMW]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
      · split_ifs with hon
        · rw [hd_eq i hon]
          have hlt := Nat.lt_div_mul_add hrpos (a := m * w i)
          have heq : r * ((m * w i) / r + 1) = (m * w i) / r * r + r := by ring
          omega
        · exact le_refl 0
      · simp only [h1, ↓reduceIte]
        rw [hd_eq i₁ h1]
        have hlt := Nat.lt_div_mul_add hrpos (a := m * w i₁)
        have heq : r * ((m * w i₁) / r + 1) = (m * w i₁) / r * r + r := by ring
        omega
    have hsplit : ∑ i : Fin n, (if on i then r * (demand M i (gridPrice M r) + 1) else 0) ≤
        r * (∑ i : Fin n, (if on i then demand M i (gridPrice M r) else 0)) + r * n := by
      have h1' : ∑ i : Fin n, (if on i then r * (demand M i (gridPrice M r) + 1) else 0) =
          r * (∑ i : Fin n, (if on i then demand M i (gridPrice M r) else 0)) +
          ∑ i : Fin n, (if on i then r else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [h1']
      refine Nat.add_le_add_left ?_ _
      calc ∑ i : Fin n, (if on i then r else 0) ≤ ∑ _i : Fin n, r :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> simp
        _ = n * r := by simp
        _ = r * n := Nat.mul_comm n r
    have hrn_lt_m : r * n < m := by
      have hrT : r < totalWeight w := by omega
      have h1' : r * n ≤ totalWeight w * n := Nat.mul_le_mul_right n (le_of_lt hrT)
      have h2' : totalWeight w * n = n * totalWeight w := Nat.mul_comm _ _
      omega
    have hmW_eq : m * W = m * r + m := by
      have : W = r + 1 := by omega
      rw [this]; ring
    have hrsum : r * (∑ i : Fin n, (if on i then demand M i (gridPrice M r) else 0)) ≤ r * m :=
      Nat.mul_le_mul_left r hsum_r
    have : m * r = r * m := Nat.mul_comm m r
    omega
  have hidx : minEFIndex M s = W := by
    have hle : minEFIndex M s ≤ W := minEFIndex_le M s (by omega) hefW
    have hge : W ≤ minEFIndex M s := by
      by_contra hlt
      push Not at hlt
      have hspec := minEFIndex_spec hM s
      exact hnot_lt (minEFIndex M s) hspec.1 hlt hspec.2
    omega
  have hp : aonPrice M s = (W : ℝ) := by
    unfold aonPrice
    rw [hidx]
    simp [gridPrice, M, weightMarket]
  have hnotie : ∀ i : Fin n, s i ≠ aonPrice M s := by
    intro i
    rw [hp]
    unfold s activeBid
    cases on i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (1 : ℝ) < (W : ℝ) := by exact_mod_cast (show 1 < W by omega)
      linarith
    · simp only [↓reduceIte]
      have : (W : ℝ) < ((totalWeight w + 1 : ℕ) : ℝ) := by exact_mod_cast (show W < totalWeight w + 1 by omega)
      linarith
  have hwin : ∀ i : Fin n, on i = true → 0 < aonAlloc M s i := by
    intro i hon
    have hgt : aonPrice M s < s i := by
      rw [hp]; unfold s activeBid; simp only [hon, ↓reduceIte]
      exact_mod_cast (show W < totalWeight w + 1 by omega)
    rw [aonAlloc_eq_demand_of_gt hM s i hgt, hp]
    unfold demand
    change 0 < min M.supply (rawDemand (((m * w i : ℕ) : ℝ)) (W : ℝ))
    rw [rawDemand_nat_div (m * w i) W hWpos]
    refine lt_min (Nat.succ_pos _) ?_
    refine Nat.div_pos ?_ hWpos
    have hwi := hw i
    have h1 : W ≤ m := by
      have : totalWeight w ≤ n * totalWeight w := Nat.le_mul_of_pos_left _ hn
      omega
    exact le_trans h1 (Nat.le_mul_of_pos_right m hwi)
  have hlose : ∀ i : Fin n, on i = false → aonAlloc M s i = 0 := by
    intro i hoff
    have hlt : s i < aonPrice M s := by
      rw [hp]; unfold s activeBid; simp only [hoff, Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast (show 1 < W by omega)
    exact aonAlloc_eq_zero_of_lt hM s i hlt
  exact ⟨hidx, hp, hnotie, hwin, hlose⟩

/-- Flipping buyer `i` from `false` to `true` in a `weightMarket` is a strict improvement
    whenever two buyers stay active and the new weight `W + w i` is strictly below `val i`. -/
lemma weightMarket_activate_step {n : ℕ} (hn : 0 < n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (val : Fin n → ℕ) (capTie : Bool) {on : Fin n → Bool}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (h1 : on i₁ = true) (h2 : on i₂ = true)
    (i : Fin n) (hoff : on i = false) (hval : activeWeight w on + w i < val i) :
    IsStrictImproveStep (weightMarket w val capTie)
      (activeBid w on) (activeBid w (Function.update on i true)) i := by
  let on' := Function.update on i true
  have h1' : on' i₁ = true := by
    by_cases h : i₁ = i
    · subst h; simp [on']
    · simp [on', Function.update_of_ne h, h1]
  have h2' : on' i₂ = true := by
    by_cases h : i₂ = i
    · subst h; simp [on']
    · simp [on', Function.update_of_ne h, h2]
  have hout1 := weightMarket_outcome hn hw val capTie hne h1 h2
  have hout2 := weightMarket_outcome hn hw val capTie hne h1' h2'
  have hW' : activeWeight w on' = activeWeight w on + w i := by
    unfold activeWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => if on j then w j else 0) (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if on' j then w j else 0) =
        ∑ j ∈ Finset.univ.erase i, (if on j then w j else 0) :=
      Finset.sum_congr rfl fun j hj => by simp [on', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    simp only [on', Function.update_self, ↓reduceIte, hoff, Bool.false_eq_true, zero_add]
    ring
  refine ⟨activeBid_nonneg w on, activeBid_nonneg w on', fun j hj => ?_, ?_⟩
  · unfold activeBid; simp [Function.update_of_ne hj]
  · unfold aonUtility
    rw [hout1.2.2.2.2 i hoff, hout2.2.1, hW']
    have hpos : (0 : ℝ) < (aonAlloc (weightMarket w val capTie) (activeBid w on') i : ℝ) := by
      exact_mod_cast hout2.2.2.2.1 i (by simp [on'])
    have hdiff : (0 : ℝ) < (val i : ℝ) - ((activeWeight w on + w i : ℕ) : ℝ) := by
      have : ((activeWeight w on + w i : ℕ) : ℝ) < (val i : ℝ) := by exact_mod_cast hval
      linarith
    have hval_eq : (weightMarket w val capTie).value i = (val i : ℝ) := rfl
    rw [hval_eq]
    simp only [Nat.cast_zero, mul_zero]
    exact mul_pos hdiff hpos

/-- Flipping buyer `i` from `true` to `false` in a `weightMarket` is a strict improvement
    whenever two other buyers stay active and `val i < activeWeight w on`. -/
lemma weightMarket_deactivate_step {n : ℕ} (hn : 0 < n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (val : Fin n → ℕ) (capTie : Bool) {on : Fin n → Bool}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (h1 : on i₁ = true) (h2 : on i₂ = true)
    (i : Fin n) (hi1 : i ≠ i₁) (hi2 : i ≠ i₂) (hon : on i = true)
    (hval : val i < activeWeight w on) :
    IsStrictImproveStep (weightMarket w val capTie)
      (activeBid w on) (activeBid w (Function.update on i false)) i := by
  let on' := Function.update on i false
  have h1' : on' i₁ = true := by simp [on', Function.update_of_ne hi1.symm, h1]
  have h2' : on' i₂ = true := by simp [on', Function.update_of_ne hi2.symm, h2]
  have hout1 := weightMarket_outcome hn hw val capTie hne h1 h2
  have hout2 := weightMarket_outcome hn hw val capTie hne h1' h2'
  refine ⟨activeBid_nonneg w on, activeBid_nonneg w on', fun j hj => ?_, ?_⟩
  · unfold activeBid; simp [Function.update_of_ne hj]
  · unfold aonUtility
    rw [hout2.2.2.2.2 i (by simp [on']), hout1.2.1]
    have hpos : (0 : ℝ) < (aonAlloc (weightMarket w val capTie) (activeBid w on) i : ℝ) := by
      exact_mod_cast hout1.2.2.2.1 i hon
    have hdiff : (val i : ℝ) - (activeWeight w on : ℝ) < 0 := by
      have : (val i : ℝ) < (activeWeight w on : ℝ) := by exact_mod_cast hval
      linarith
    have hval_eq : (weightMarket w val capTie).value i = (val i : ℝ) := rfl
    rw [hval_eq]
    simp only [Nat.cast_zero, mul_zero]
    exact mul_neg_of_neg_of_pos hdiff hpos

/-!
### Executable 2-Bid Flip-List Combinator

Represent a two-bid path on `weightMarket w val capTie` by an initial mask `init : Fin n → Bool`
and a list of flips `steps : List (Fin n × Bool)`. Validity, price crossings, and decrease-run
counts are purely additive under list concatenation `++`.
-/

/-- Active mask after executing a list of flips `steps` from `init`. -/
def runFlips {n : ℕ} (init : Fin n → Bool) (steps : List (Fin n × Bool)) : Fin n → Bool :=
  steps.foldl (fun on p => Function.update on p.1 p.2) init

lemma runFlips_nil {n : ℕ} (init : Fin n → Bool) : runFlips init [] = init := rfl

lemma runFlips_cons {n : ℕ} (init : Fin n → Bool) (p : Fin n × Bool) (rest : List (Fin n × Bool)) :
    runFlips init (p :: rest) = runFlips (Function.update init p.1 p.2) rest := rfl

lemma runFlips_append {n : ℕ} (init : Fin n → Bool) (s₁ s₂ : List (Fin n × Bool)) :
    runFlips init (s₁ ++ s₂) = runFlips (runFlips init s₁) s₂ :=
  List.foldl_append

/-- A flip list is valid on `(w, val)` with permanent buyers `i₁ ≠ i₂` if every flip toggles
    a non-permanent buyer in a strictly profitable direction while keeping `i₁, i₂` active. -/
def ValidFlips {n : ℕ} (w val : Fin n → ℕ) (i₁ i₂ : Fin n) :
    (Fin n → Bool) → List (Fin n × Bool) → Prop
  | on, [] => on i₁ = true ∧ on i₂ = true
  | on, (i, b) :: rest =>
      on i₁ = true ∧ on i₂ = true ∧
      i ≠ i₁ ∧ i ≠ i₂ ∧ on i ≠ b ∧
      (b = true → activeWeight w on + w i < val i) ∧
      (b = false → val i < activeWeight w on) ∧
      ValidFlips w val i₁ i₂ (Function.update on i b) rest

lemma validFlips_end_perm {n : ℕ} {w val : Fin n → ℕ} {i₁ i₂ : Fin n}
    {on : Fin n → Bool} {steps : List (Fin n × Bool)}
    (hv : ValidFlips w val i₁ i₂ on steps) :
    runFlips on steps i₁ = true ∧ runFlips on steps i₂ = true := by
  induction steps generalizing on with
  | nil => exact hv
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    exact ih hv.2.2.2.2.2.2.2

lemma validFlips_append {n : ℕ} {w val : Fin n → ℕ} {i₁ i₂ : Fin n}
    {on : Fin n → Bool} {s₁ s₂ : List (Fin n × Bool)}
    (h1 : ValidFlips w val i₁ i₂ on s₁) (h2 : ValidFlips w val i₁ i₂ (runFlips on s₁) s₂) :
    ValidFlips w val i₁ i₂ on (s₁ ++ s₂) := by
  induction s₁ generalizing on with
  | nil => exact h2
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    rcases h1 with ⟨ha, hb, hc, hd, he, hf, hg, hrest⟩
    exact ⟨ha, hb, hc, hd, he, hf, hg, ih hrest h2⟩

/-- Upward crossing count of threshold `a : ℕ` (strict integer crossing `W ≤ a < W'`) along `steps`. -/
def flipUp {n : ℕ} (w : Fin n → ℕ) (a : ℕ) : (Fin n → Bool) → List (Fin n × Bool) → ℕ
  | _, [] => 0
  | on, (i, b) :: rest =>
      let on' := Function.update on i b
      (if activeWeight w on ≤ a ∧ a < activeWeight w on' then 1 else 0) +
      flipUp w a on' rest

/-- Downward crossing count of threshold `a : ℕ` (`W' ≤ a < W`) along `steps`. -/
def flipDown {n : ℕ} (w : Fin n → ℕ) (a : ℕ) : (Fin n → Bool) → List (Fin n × Bool) → ℕ
  | _, [] => 0
  | on, (i, b) :: rest =>
      let on' := Function.update on i b
      (if activeWeight w on' ≤ a ∧ a < activeWeight w on then 1 else 0) +
      flipDown w a on' rest

/-- Count of deactivation steps `(i, false)` by buyer `i` in `steps`. -/
def flipDecs {n : ℕ} (i : Fin n) (steps : List (Fin n × Bool)) : ℕ :=
  steps.countP fun p => decide (p.1 = i ∧ p.2 = false)

lemma flipUp_append {n : ℕ} (w : Fin n → ℕ) (a : ℕ) (on : Fin n → Bool)
    (s₁ s₂ : List (Fin n × Bool)) :
    flipUp w a on (s₁ ++ s₂) = flipUp w a on s₁ + flipUp w a (runFlips on s₁) s₂ := by
  induction s₁ generalizing on with
  | nil => simp [flipUp, runFlips]
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    simp only [List.cons_append, flipUp, runFlips_cons, ih]
    ring

lemma flipDown_append {n : ℕ} (w : Fin n → ℕ) (a : ℕ) (on : Fin n → Bool)
    (s₁ s₂ : List (Fin n × Bool)) :
    flipDown w a on (s₁ ++ s₂) = flipDown w a on s₁ + flipDown w a (runFlips on s₁) s₂ := by
  induction s₁ generalizing on with
  | nil => simp [flipDown, runFlips]
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    simp only [List.cons_append, flipDown, runFlips_cons, ih]
    ring

lemma flipDecs_append {n : ℕ} (i : Fin n) (s₁ s₂ : List (Fin n × Bool)) :
    flipDecs i (s₁ ++ s₂) = flipDecs i s₁ + flipDecs i s₂ :=
  List.countP_append

/-- Every visited active mask satisfies a predicate `P`. -/
def FlipsAllMasks {n : ℕ} (P : (Fin n → Bool) → Prop) :
    (Fin n → Bool) → List (Fin n × Bool) → Prop
  | on, [] => P on
  | on, (i, b) :: rest => P on ∧ FlipsAllMasks P (Function.update on i b) rest

lemma flipsAllMasks_append {n : ℕ} {P : (Fin n → Bool) → Prop}
    {on : Fin n → Bool} {s₁ s₂ : List (Fin n × Bool)}
    (h1 : FlipsAllMasks P on s₁) (h2 : FlipsAllMasks P (runFlips on s₁) s₂) :
    FlipsAllMasks P on (s₁ ++ s₂) := by
  induction s₁ generalizing on with
  | nil => exact h2
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    exact ⟨h1.1, ih h1.2 h2⟩

/-- Convert a valid flip list into `(states, movers)` on `weightMarket w val capTie`, preserving
    validity, two-bid property, tie-freedom, crossing counts, and decrease-run counts! -/
lemma validFlips_to_improvePath {n : ℕ} (hn : 0 < n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (val : Fin n → ℕ) (capTie : Bool) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (init : Fin n → Bool) (steps : List (Fin n × Bool))
    (hv : ValidFlips w val i₁ i₂ init steps) :
    let M := weightMarket w val capTie
    ∃ (states : Fin (steps.length + 1) → Fin n → ℝ) (movers : Fin steps.length → Fin n),
      IsImprovePath M states movers ∧
      UsesTwoIntBids states ∧
      NoTiesOnPath M states ∧
      (∀ a : ℕ, upCrossings M states (a : ℝ) = flipUp w a init steps) ∧
      (∀ a : ℕ, downCrossings M states (a : ℝ) = flipDown w a init steps) ∧
      (∀ i : Fin n, decRunCount states movers i = flipDecs i steps) := by
  intro M
  let maskAt : Fin (steps.length + 1) → Fin n → Bool := fun r => runFlips init (steps.take r.val)
  let states : Fin (steps.length + 1) → Fin n → ℝ := fun r => activeBid w (maskAt r)
  let movers : Fin steps.length → Fin n := fun t => (steps.get t).1
  -- Helper: maskAt r satisfies ValidFlips on steps.drop r.val.
  have hdrop : ∀ r : Fin (steps.length + 1),
      ValidFlips w val i₁ i₂ (maskAt r) (steps.drop r.val) := by
    intro r
    have haux : ∀ (k : ℕ) (on : Fin n → Bool) (l : List (Fin n × Bool)),
        k ≤ l.length → ValidFlips w val i₁ i₂ on l →
        ValidFlips w val i₁ i₂ (runFlips on (l.take k)) (l.drop k) := by
      intro k
      induction k with
      | zero => intro on l _ h; simpa [runFlips] using h
      | succ k ih =>
        intro on l hkl h
        cases l with
        | nil => simp at hkl
        | cons p rest =>
          rcases p with ⟨i, b⟩
          simp only [List.take_succ_cons, List.drop_succ_cons, runFlips_cons]
          exact ih _ _ (Nat.le_of_succ_le_succ hkl) h.2.2.2.2.2.2.2
    exact haux r.val init steps (Nat.le_of_lt_succ r.isLt) hv
  have hperm : ∀ r : Fin (steps.length + 1), maskAt r i₁ = true ∧ maskAt r i₂ = true := by
    intro r
    have hd := hdrop r
    cases h : steps.drop r.val with
    | nil => rw [h] at hd; exact hd
    | cons p rest => rw [h] at hd; exact ⟨hd.1, hd.2.1⟩
  have hstep_rel : ∀ t : Fin steps.length,
      maskAt t.succ = Function.update (maskAt t.castSucc) (steps.get t).1 (steps.get t).2 := by
    intro t
    have htake : steps.take (t.val + 1) = steps.take t.val ++ [steps.get t] :=
      List.take_succ_eq_append_getElem t.isLt
    change runFlips init (steps.take (t.val + 1)) =
      Function.update (runFlips init (steps.take t.val)) (steps.get t).1 (steps.get t).2
    rw [htake, runFlips_append]
    rfl
  have hstep_valid : ∀ t : Fin steps.length,
      let on := maskAt t.castSucc
      let p := steps.get t
      on i₁ = true ∧ on i₂ = true ∧ p.1 ≠ i₁ ∧ p.1 ≠ i₂ ∧ on p.1 ≠ p.2 ∧
      (p.2 = true → activeWeight w on + w p.1 < val p.1) ∧
      (p.2 = false → val p.1 < activeWeight w on) := by
    intro t
    have hd := hdrop t.castSucc
    have hcons : steps.drop t.val = steps.get t :: steps.drop (t.val + 1) :=
      List.drop_eq_getElem_cons t.isLt
    change ValidFlips w val i₁ i₂ (maskAt t.castSucc) (steps.drop t.val) at hd
    rw [hcons] at hd
    rcases hget : steps.get t with ⟨i, b⟩
    rw [hget] at hd
    exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩
  have hpath : IsImprovePath M states movers := by
    refine ⟨activeBid_nonneg w _, fun t => ?_⟩
    have hsv := hstep_valid t
    have hrel := hstep_rel t
    change IsStrictImproveStep M (activeBid w (maskAt t.castSucc)) (activeBid w (maskAt t.succ)) (steps.get t).1
    rw [hrel]
    rcases hget : steps.get t with ⟨i, b⟩
    dsimp only at hsv
    rw [hget] at hsv
    cases b
    · have hon : maskAt t.castSucc i = true := by
        cases h : maskAt t.castSucc i
        · exact absurd h hsv.2.2.2.2.1
        · rfl
      exact weightMarket_deactivate_step hn hw val capTie hne hsv.1 hsv.2.1 i
        hsv.2.2.1 hsv.2.2.2.1 hon (hsv.2.2.2.2.2.2 rfl)
    · have hoff : maskAt t.castSucc i = false := by
        cases h : maskAt t.castSucc i
        · rfl
        · exact absurd h hsv.2.2.2.2.1
      exact weightMarket_activate_step hn hw val capTie hne hsv.1 hsv.2.1 i
        hoff (hsv.2.2.2.2.2.1 rfl)
  have htwo : UsesTwoIntBids states := by
    have hTpos : 1 ≤ totalWeight w := by
      have h0 : Fin n := ⟨0, hn⟩
      calc 1 ≤ w h0 := hw h0
        _ ≤ totalWeight w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
    refine ⟨1, totalWeight w + 1, by omega, fun r i => ?_⟩
    unfold states activeBid
    cases maskAt r i <;> simp
  have hnotie : NoTiesOnPath M states := fun r i =>
    (weightMarket_outcome hn hw val capTie hne (hperm r).1 (hperm r).2).2.2.1 i
  have hprice : ∀ r : Fin (steps.length + 1), aonPrice M (states r) = (activeWeight w (maskAt r) : ℝ) :=
    fun r => (weightMarket_outcome hn hw val capTie hne (hperm r).1 (hperm r).2).2.1
  -- Bridge Finset.filter.card on Fin l.length with recursive flipUp/flipDown/flipDecs.
  have hup_eq : ∀ a : ℕ, upCrossings M states (a : ℝ) = flipUp w a init steps := by
    intro a
    have hgen : ∀ (l : List (Fin n × Bool)) (on : Fin n → Bool),
        (Finset.univ.filter fun t : Fin l.length =>
          activeWeight w (runFlips on (l.take t.val)) ≤ a ∧
          a < activeWeight w (runFlips on (l.take (t.val + 1)))).card =
        flipUp w a on l := by
      intro l
      induction l with
      | nil => intro on; simp [flipUp]
      | cons p rest ih =>
        intro on
        rcases p with ⟨i, b⟩
        let P : Fin (rest.length + 1) → Prop := fun t =>
          activeWeight w (runFlips on ((i, b) :: rest |>.take t.val)) ≤ a ∧
          a < activeWeight w (runFlips on ((i, b) :: rest |>.take (t.val + 1)))
        have hsplit : (Finset.univ.filter P).card =
            (if P 0 then 1 else 0) +
            (Finset.univ.filter fun t : Fin rest.length => P t.succ).card := by
          have h1 : Finset.univ.filter P =
              (if P 0 then {0} else ∅) ∪
              (Finset.univ.filter fun t : Fin rest.length => P t.succ).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext t
            refine Fin.cases ?_ ?_ t
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map, Function.Embedding.coeFn_mk]
              split_ifs with h0
              · simp [h0]
              · simp [h0]
            · intro t'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
              split_ifs <;> simp
          have hdisj : Disjoint (if P 0 then ({0} : Finset (Fin (rest.length + 1))) else ∅)
              ((Finset.univ.filter fun t : Fin rest.length => P t.succ).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            rw [Finset.mem_map] at ht2
            obtain ⟨t', _, rfl⟩ := ht2
            split_ifs at ht1 <;> simp at ht1
          rw [h1, Finset.card_union_of_disjoint hdisj, Finset.card_map]
          split_ifs <;> simp
        change (Finset.univ.filter P).card = _
        rw [hsplit]
        have hP0 : P 0 ↔ activeWeight w on ≤ a ∧ a < activeWeight w (Function.update on i b) := by
          simp [P, runFlips]
        have hPsucc : ∀ t : Fin rest.length,
            P t.succ ↔
            activeWeight w (runFlips (Function.update on i b) (rest.take t.val)) ≤ a ∧
            a < activeWeight w (runFlips (Function.update on i b) (rest.take (t.val + 1))) := by
          intro t; simp [P, runFlips_cons]
        simp only [flipUp, hP0, hPsucc, ih]
    unfold upCrossings
    have hfilt : (Finset.univ.filter fun t : Fin steps.length =>
        aonPrice M (states t.castSucc) ≤ (a : ℝ) ∧ (a : ℝ) < aonPrice M (states t.succ)) =
        (Finset.univ.filter fun t : Fin steps.length =>
          activeWeight w (runFlips init (steps.take t.val)) ≤ a ∧
          a < activeWeight w (runFlips init (steps.take (t.val + 1)))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprice]
      change ((activeWeight w (runFlips init (steps.take t.val)) : ℝ) ≤ (a : ℝ) ∧
        (a : ℝ) < (activeWeight w (runFlips init (steps.take (t.val + 1))) : ℝ)) ↔ _
      exact_mod_cast Iff.rfl
    rw [hfilt]
    exact hgen steps init
  have hdown_eq : ∀ a : ℕ, downCrossings M states (a : ℝ) = flipDown w a init steps := by
    intro a
    have hgen : ∀ (l : List (Fin n × Bool)) (on : Fin n → Bool),
        (Finset.univ.filter fun t : Fin l.length =>
          activeWeight w (runFlips on (l.take (t.val + 1))) ≤ a ∧
          a < activeWeight w (runFlips on (l.take t.val))).card =
        flipDown w a on l := by
      intro l
      induction l with
      | nil => intro on; simp [flipDown]
      | cons p rest ih =>
        intro on
        rcases p with ⟨i, b⟩
        let P : Fin (rest.length + 1) → Prop := fun t =>
          activeWeight w (runFlips on ((i, b) :: rest |>.take (t.val + 1))) ≤ a ∧
          a < activeWeight w (runFlips on ((i, b) :: rest |>.take t.val))
        have hsplit : (Finset.univ.filter P).card =
            (if P 0 then 1 else 0) +
            (Finset.univ.filter fun t : Fin rest.length => P t.succ).card := by
          have h1 : Finset.univ.filter P =
              (if P 0 then {0} else ∅) ∪
              (Finset.univ.filter fun t : Fin rest.length => P t.succ).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext t
            refine Fin.cases ?_ ?_ t
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map, Function.Embedding.coeFn_mk]
              split_ifs with h0 <;> simp [h0]
            · intro t'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
              split_ifs <;> simp
          have hdisj : Disjoint (if P 0 then ({0} : Finset (Fin (rest.length + 1))) else ∅)
              ((Finset.univ.filter fun t : Fin rest.length => P t.succ).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            rw [Finset.mem_map] at ht2
            obtain ⟨t', _, rfl⟩ := ht2
            split_ifs at ht1 <;> simp at ht1
          rw [h1, Finset.card_union_of_disjoint hdisj, Finset.card_map]
          split_ifs <;> simp
        change (Finset.univ.filter P).card = _
        rw [hsplit]
        have hP0 : P 0 ↔ activeWeight w (Function.update on i b) ≤ a ∧ a < activeWeight w on := by
          simp [P, runFlips]
        have hPsucc : ∀ t : Fin rest.length,
            P t.succ ↔
            activeWeight w (runFlips (Function.update on i b) (rest.take (t.val + 1))) ≤ a ∧
            a < activeWeight w (runFlips (Function.update on i b) (rest.take t.val)) := by
          intro t; simp [P, runFlips_cons]
        simp only [flipDown, hP0, hPsucc, ih]
    unfold downCrossings
    have hfilt : (Finset.univ.filter fun t : Fin steps.length =>
        aonPrice M (states t.succ) ≤ (a : ℝ) ∧ (a : ℝ) < aonPrice M (states t.castSucc)) =
        (Finset.univ.filter fun t : Fin steps.length =>
          activeWeight w (runFlips init (steps.take (t.val + 1))) ≤ a ∧
          a < activeWeight w (runFlips init (steps.take t.val))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprice]
      change ((activeWeight w (runFlips init (steps.take (t.val + 1))) : ℝ) ≤ (a : ℝ) ∧
        (a : ℝ) < (activeWeight w (runFlips init (steps.take t.val)) : ℝ)) ↔ _
      exact_mod_cast Iff.rfl
    rw [hfilt]
    exact hgen steps init
  -- On a 2-bid path, every decrease step (i, false) starts its own maximal decrease run!
  have hdec_eq : ∀ i : Fin n, decRunCount states movers i = flipDecs i steps := by
    intro i
    have hTpos : 1 ≤ totalWeight w := by
      have h0 : Fin n := ⟨0, hn⟩
      calc 1 ≤ w h0 := hw h0
        _ ≤ totalWeight w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
    have hlo_lt_hi : (1 : ℝ) < ((totalWeight w + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < totalWeight w + 1 by omega)
    have hconst_between : ∀ t' t : Fin steps.length, t' < t →
        (∀ t'' : Fin steps.length, t' < t'' → t'' < t → movers t'' ≠ i) →
        states t.castSucc i = states t'.succ i := by
      intro t' t hlt himm
      suffices ∀ d : ℕ, ∀ (r₁ r₂ : Fin (steps.length + 1)), r₂.val = r₁.val + d →
          (∀ u : Fin steps.length, r₁.val ≤ u.val → u.val < r₂.val → movers u ≠ i) →
          states r₂ i = states r₁ i by
        refine this (t.val - (t'.val + 1)) t'.succ t.castSucc (by simp; omega) fun u hu1 hu2 => ?_
        exact himm u (by change t'.val < u.val; simp at hu1; omega) (by change u.val < t.val; simp at hu2; exact hu2)
      intro d
      induction d with
      | zero => intro r₁ r₂ hd _; have : r₁ = r₂ := Fin.ext (by omega); subst this; rfl
      | succ d ih =>
        intro r₁ r₂ hd hno
        have hu_lt : r₁.val + d < steps.length := by have := r₂.isLt; omega
        let u : Fin steps.length := ⟨r₁.val + d, hu_lt⟩
        have hu_succ : u.succ = r₂ := Fin.ext (by simp [u]; omega)
        rw [← hu_succ]
        have hstep_eq : states u.succ i = states u.castSucc i :=
          (hpath.2 u).2.2.1 i (Ne.symm (hno u (by simp [u]) (by simp [u]; omega)))
        rw [hstep_eq]
        exact ih r₁ u.castSucc (by simp [u]) fun v hv1 hv2 => hno v hv1 (by simp [u] at hv2; omega)
    have hfilt_dec :
        (Finset.univ.filter fun t : Fin steps.length =>
          movers t = i ∧ states t.succ i < states t.castSucc i ∧
          ∀ t' : Fin steps.length, t' < t → movers t' = i →
            (∀ t'' : Fin steps.length, t' < t'' → t'' < t → movers t'' ≠ i) →
            states t'.castSucc i < states t'.succ i) =
        (Finset.univ.filter fun t : Fin steps.length =>
          (steps.get t).1 = i ∧ (steps.get t).2 = false) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hrel := hstep_rel t
      have hsv := hstep_valid t
      constructor
      · rintro ⟨hm, hlt, _⟩
        refine ⟨hm, ?_⟩
        cases hb : (steps.get t).2
        · rfl
        · have hbid1 : states t.succ i = ((totalWeight w + 1 : ℕ) : ℝ) := by
            unfold states activeBid; rw [hrel, ← hm, Function.update_self, hb]; simp
          have hbid0 : states t.castSucc i ≤ ((totalWeight w + 1 : ℕ) : ℝ) := by
            unfold states activeBid; cases maskAt t.castSucc i <;> simp
          linarith
      · rintro ⟨hm, hb⟩
        have hon : maskAt t.castSucc i = true := by
          have hne' := hsv.2.2.2.2.1
          rw [hm, hb] at hne'
          cases h : maskAt t.castSucc i
          · exact absurd h hne'
          · rfl
        have hs0 : states t.castSucc i = ((totalWeight w + 1 : ℕ) : ℝ) := by
          unfold states activeBid; simp [hon]
        have hs1 : states t.succ i = (1 : ℝ) := by
          unfold states activeBid; rw [hrel, hm, hb, Function.update_self]; simp
        refine ⟨hm, by linarith, fun t' ht' hm' himm => ?_⟩
        have hsame := hconst_between t' t ht' himm
        have hhi' : states t'.succ i = ((totalWeight w + 1 : ℕ) : ℝ) := by linarith
        have hne_step : states t'.castSucc i ≠ states t'.succ i := by
          rcases move_bid_ne (weightMarket_valid hn w hw val capTie) hpath (t := t') with h1 | h2
          · rw [hm'] at h1; exact ne_of_lt h1
          · rw [hm'] at h2; exact ne_of_gt h2
        have hlo' : states t'.castSucc i = (1 : ℝ) := by
          rw [hhi'] at hne_step
          unfold states activeBid at hne_step ⊢
          cases h : maskAt t'.castSucc i
          · simp
          · simp only [h, ↓reduceIte] at hne_step
            exact absurd rfl hne_step
        linarith
    unfold decRunCount flipDecs
    rw [hfilt_dec]
    -- Count on Fin steps.length equals List.countP.
    have hcnt : ∀ (l : List (Fin n × Bool)),
        (Finset.univ.filter fun t : Fin l.length => (l.get t).1 = i ∧ (l.get t).2 = false).card =
        l.countP fun p => decide (p.1 = i ∧ p.2 = false) := by
      intro l
      induction l with
      | nil => simp
      | cons p rest ih =>
        let Q : Fin (rest.length + 1) → Prop := fun t =>
          ((p :: rest).get t).1 = i ∧ ((p :: rest).get t).2 = false
        have hsplit : (Finset.univ.filter Q).card =
            (if Q 0 then 1 else 0) +
            (Finset.univ.filter fun t : Fin rest.length => Q t.succ).card := by
          have h1 : Finset.univ.filter Q =
              (if Q 0 then {0} else ∅) ∪
              (Finset.univ.filter fun t : Fin rest.length => Q t.succ).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext t
            refine Fin.cases ?_ ?_ t
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map, Function.Embedding.coeFn_mk]
              split_ifs with h0 <;> simp [h0]
            · intro t'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
              split_ifs <;> simp
          have hdisj : Disjoint (if Q 0 then ({0} : Finset (Fin (rest.length + 1))) else ∅)
              ((Finset.univ.filter fun t : Fin rest.length => Q t.succ).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            rw [Finset.mem_map] at ht2
            obtain ⟨t', _, rfl⟩ := ht2
            split_ifs at ht1 <;> simp at ht1
          rw [h1, Finset.card_union_of_disjoint hdisj, Finset.card_map]
          split_ifs <;> simp
        change (Finset.univ.filter Q).card = _
        rw [hsplit, List.countP_cons]
        have hQ0 : (if Q 0 then 1 else 0) = if decide (p.1 = i ∧ p.2 = false) then 1 else 0 := by
          by_cases h : p.1 = i ∧ p.2 = false <;> simp [Q, h]
        have hQsucc : (Finset.univ.filter fun t : Fin rest.length => Q t.succ).card =
            rest.countP fun q => decide (q.1 = i ∧ q.2 = false) := by
          simpa [Q] using ih
        rw [hQ0, hQsucc, add_comm]
    exact hcnt steps
  exact ⟨states, movers, hpath, htwo, hnotie, hup_eq, hdown_eq, hdec_eq⟩

/-!
### Section 5: Simultaneous Sharpness Construction (`C6`)

Given `d' : ℕ`, `counts : Fin d' → ℕ` (all `≥ 1`), and `b ≥ 1`:
Let `U = ∑ j : Fin d', counts j`, `n₁ = b + 3 + U`, `n = n₁ + U`.
Buyer index layout in `Fin n`:
- `0, 1`: permanent buyers (weight `1`, value `tNat 0`),
- `2 .. b + 1`: bottom-group buyers (weight `1`, value `tNat 0`),
- `b + 2`: extra initial buyer (weight `tNat d' + 1`, value `tNat 0`),
- `b + 3 + p` (`0 ≤ p < U`): left buyer of pair `p` (weight `w (tierOf p + 1)`, value `tNat 0`),
- `n₁ + p` (`0 ≤ p < U`): right buyer of pair `p` (weight `w (tierOf p + 1)`, value `tNat (tierOf p + 1)`).
-/

section Construction

variable (d' : ℕ) (counts : Fin d' → ℕ) (b : ℕ)

/-- Safe natural-indexed tier count: `counts ⟨j, _⟩` for `j < d'`, else `0`. -/
def cNat (j : ℕ) : ℕ :=
  if h : j < d' then counts ⟨j, h⟩ else 0

/-- Prefix sum of upper-tier counts `∑_{r < j} cNat r`. -/
def cPref : ℕ → ℕ
  | 0 => 0
  | j + 1 => cPref j + cNat d' counts j

/-- Total upper-tier pairs `U = cPref d'`. -/
def totalPairs : ℕ := cPref d' counts d'

lemma cPref_eq_sum_lt (j : ℕ) (hj : j ≤ d') :
    cPref d' counts j = ∑ r ∈ Finset.univ.filter (fun r : Fin d' => r.val < j), counts r := by
  induction j with
  | zero => simp [cPref]
  | succ j ih =>
    have hjd' : j < d' := hj
    have hfilt : (Finset.univ.filter fun r : Fin d' => r.val < j + 1) =
        insert ⟨j, hjd'⟩ (Finset.univ.filter fun r : Fin d' => r.val < j) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨j, hjd'⟩ : Fin d') ∉ Finset.univ.filter (fun r : Fin d' => r.val < j) := by
      simp
    rw [cPref, ih (Nat.le_of_succ_le hj), hfilt, Finset.sum_insert hnotmem, cNat]
    simp only [hjd', ↓reduceDIte]
    ring

lemma totalPairs_eq_sum : totalPairs d' counts = ∑ j : Fin d', counts j := by
  unfold totalPairs
  rw [cPref_eq_sum_lt d' counts d' (le_refl d')]
  congr 1; ext r; simp

/-- Pair weight `w_j` (`w 0 = 0`, `w (j + 1) = S j + w j + 2`) and cumulative weight `S_j`
    (`S 0 = b`, `S (j + 1) = S j + cNat j * w (j + 1)`), computed jointly by simple recursion. -/
def tierWS : ℕ → ℕ × ℕ
  | 0 => (0, b)
  | j + 1 =>
      let prev := tierWS j
      let wj := prev.2 + prev.1 + 2
      (wj, prev.2 + cNat d' counts j * wj)

def tierW (j : ℕ) : ℕ := (tierWS d' counts b j).1
def tierS (j : ℕ) : ℕ := (tierWS d' counts b j).2

lemma tierW_zero : tierW d' counts b 0 = 0 := rfl
lemma tierS_zero : tierS d' counts b 0 = b := rfl
lemma tierW_succ (j : ℕ) :
    tierW d' counts b (j + 1) = tierS d' counts b j + tierW d' counts b j + 2 := rfl
lemma tierS_succ (j : ℕ) :
    tierS d' counts b (j + 1) = tierS d' counts b j + cNat d' counts j * tierW d' counts b (j + 1) := rfl

lemma tierS_ge_b (j : ℕ) : b ≤ tierS d' counts b j := by
  induction j with
  | zero => exact le_refl b
  | succ j ih => rw [tierS_succ]; omega

lemma tierW_strictMono : StrictMono (tierW d' counts b) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [tierW_succ]; omega

lemma tierW_pos {j : ℕ} (hj : 1 ≤ j) : 1 ≤ tierW d' counts b j := by
  cases j with
  | zero => omega
  | succ j => rw [tierW_succ]; omega

/-- Balanced active weight `M_bal = 2 + S_{d'}`. -/
def balWeight : ℕ := 2 + tierS d' counts b d'

/-- Integer true value of tier `j` (`0 ≤ j ≤ d'`): `t_j = M_bal + w_j + 1`. -/
def tierValNat (j : ℕ) : ℕ := balWeight d' counts b + tierW d' counts b j + 1

lemma tierValNat_strictMono : StrictMono (tierValNat d' counts b) := by
  intro i j hij
  unfold tierValNat
  have := tierW_strictMono d' counts b hij
  omega

/-- Tier index `j ∈ {0, ..., d' - 1}` of pair `p < totalPairs d' counts`:
    the unique `j` with `cPref j ≤ p < cPref (j + 1)`. -/
noncomputable def pairTier (p : ℕ) : ℕ :=
  sInf {j : ℕ | p < cPref d' counts (j + 1)}

lemma cPref_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : cPref d' counts j₁ ≤ cPref d' counts j₂ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [cPref]; omega

lemma pairTier_spec {p : ℕ} (hp : p < totalPairs d' counts) :
    pairTier d' counts p < d' ∧
    cPref d' counts (pairTier d' counts p) ≤ p ∧
    p < cPref d' counts (pairTier d' counts p + 1) := by
  have hd_pos : 0 < d' := by
    by_contra h0
    have hd0 : d' = 0 := by omega
    subst hd0
    simp [totalPairs, cPref] at hp
  have hd_sub : d' - 1 + 1 = d' := by omega
  have hex : ∃ j : ℕ, p < cPref d' counts (j + 1) :=
    ⟨d' - 1, by rw [hd_sub]; exact hp⟩
  have hmem : p < cPref d' counts (pairTier d' counts p + 1) := Nat.sInf_mem hex
  have hlt_d' : pairTier d' counts p < d' := by
    have hk : p < cPref d' counts (d' - 1 + 1) := by rw [hd_sub]; exact hp
    have hle := Nat.sInf_le (s := {j : ℕ | p < cPref d' counts (j + 1)}) hk
    change pairTier d' counts p ≤ d' - 1 at hle
    omega
  have hge_pref : cPref d' counts (pairTier d' counts p) ≤ p := by
    cases hpt : pairTier d' counts p with
    | zero => simp [cPref]
    | succ m =>
      by_contra hlt
      push Not at hlt
      have hle := Nat.sInf_le (s := {j : ℕ | p < cPref d' counts (j + 1)}) hlt
      change pairTier d' counts p ≤ m at hle
      omega
  exact ⟨hlt_d', hge_pref, hmem⟩

lemma pairTier_eq_iff {p j : ℕ} (hjd' : j < d') :
    (p < totalPairs d' counts ∧ pairTier d' counts p = j) ↔
    (cPref d' counts j ≤ p ∧ p < cPref d' counts (j + 1)) := by
  constructor
  · rintro ⟨hp, rfl⟩
    have hs := pairTier_spec d' counts hp
    exact ⟨hs.2.1, hs.2.2⟩
  · rintro ⟨h1, h2⟩
    have hp : p < totalPairs d' counts :=
      lt_of_lt_of_le h2 (cPref_mono d' counts (Nat.succ_le_of_lt hjd'))
    have hs := pairTier_spec d' counts hp
    refine ⟨hp, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := cPref_mono d' counts (show pairTier d' counts p + 1 ≤ j by omega)
      omega
    · have := cPref_mono d' counts (show j + 1 ≤ pairTier d' counts p by omega)
      omega

/-- Lowest-tier buyer count `n₁ = b + 3 + totalPairs`. -/
def lowCount : ℕ := b + 3 + totalPairs d' counts

/-- Total buyer count `n = lowCount + totalPairs`. -/
def totBuyers : ℕ := lowCount d' counts b + totalPairs d' counts

/-- Integer weight assigned to buyer `i : Fin (totBuyers d' counts b)`. -/
noncomputable def buyerWeight (i : Fin (totBuyers d' counts b)) : ℕ :=
  if i.val < b + 2 then 1
  else if i.val = b + 2 then tierValNat d' counts b d' + 1
  else if i.val < lowCount d' counts b then
    tierW d' counts b (pairTier d' counts (i.val - (b + 3)) + 1)
  else
    tierW d' counts b (pairTier d' counts (i.val - lowCount d' counts b) + 1)

/-- Integer true value assigned to buyer `i : Fin (totBuyers d' counts b)`. -/
noncomputable def buyerValNat (i : Fin (totBuyers d' counts b)) : ℕ :=
  if i.val < lowCount d' counts b then tierValNat d' counts b 0
  else tierValNat d' counts b (pairTier d' counts (i.val - lowCount d' counts b) + 1)

lemma buyerWeight_pos (i : Fin (totBuyers d' counts b)) : 1 ≤ buyerWeight d' counts b i := by
  unfold buyerWeight
  split_ifs
  · exact le_refl 1
  · omega
  · exact tierW_pos d' counts b (Nat.succ_pos _)
  · exact tierW_pos d' counts b (Nat.succ_pos _)

/-- Buyer index helpers in `Fin (totBuyers d' counts b)`. -/
def perm0Idx : Fin (totBuyers d' counts b) := ⟨0, by unfold totBuyers lowCount; omega⟩
def perm1Idx : Fin (totBuyers d' counts b) := ⟨1, by unfold totBuyers lowCount; omega⟩
def extraIdx : Fin (totBuyers d' counts b) := ⟨b + 2, by unfold totBuyers lowCount; omega⟩

def botIdx (u : Fin b) : Fin (totBuyers d' counts b) :=
  ⟨2 + u.val, by unfold totBuyers lowCount; have := u.isLt; omega⟩

def leftIdx (p : ℕ) (hp : p < totalPairs d' counts) : Fin (totBuyers d' counts b) :=
  ⟨b + 3 + p, by unfold totBuyers lowCount; omega⟩

def rightIdx (p : ℕ) (hp : p < totalPairs d' counts) : Fin (totBuyers d' counts b) :=
  ⟨lowCount d' counts b + p, by unfold totBuyers lowCount; omega⟩

/-- Balanced mask where all pairs in tiers `< k` have their RIGHT buyer active and all pairs
    in tiers `≥ k` have their LEFT buyer active; permanent and bottom buyers are active,
    extra buyer is inactive. (Wait: we parameterize by `side : Fin (totalPairs) → Bool`
    where `false` = left active, `true` = right active!) -/
def balMask (side : ℕ → Bool) : Fin (totBuyers d' counts b) → Bool := fun i =>
  if i.val < b + 2 then true
  else if i.val = b + 2 then false
  else if i.val < lowCount d' counts b then !(side (i.val - (b + 3)))
  else side (i.val - lowCount d' counts b)

/-- Initial mask: permanent, bottom, extra, and ALL right buyers active; all left buyers inactive. -/
def initMask : Fin (totBuyers d' counts b) → Bool := fun i =>
  if i.val < b + 3 then true
  else if i.val < lowCount d' counts b then false
  else true

lemma pair_weights_sum (k : ℕ) (hk : k ≤ d') :
    ∑ p ∈ Finset.range (cPref d' counts k), tierW d' counts b (pairTier d' counts p + 1) =
    tierS d' counts b k - b := by
  induction k with
  | zero => simp [cPref, tierS_zero]
  | succ k ih =>
    have hkd' : k < d' := hk
    have hpref : cPref d' counts (k + 1) = cPref d' counts k + cNat d' counts k := rfl
    rw [hpref, Finset.sum_range_add, ih (Nat.le_of_succ_le hk)]
    have hblock :
        ∑ x ∈ Finset.range (cNat d' counts k),
          tierW d' counts b (pairTier d' counts (cPref d' counts k + x) + 1) =
        cNat d' counts k * tierW d' counts b (k + 1) := by
      calc _ = ∑ _x ∈ Finset.range (cNat d' counts k), tierW d' counts b (k + 1) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxlt : x < cNat d' counts k := Finset.mem_range.mp hx
            have hpt : pairTier d' counts (cPref d' counts k + x) = k :=
              ((pairTier_eq_iff d' counts hkd').mpr ⟨Nat.le_add_right _ _, by rw [cPref]; omega⟩).2
            rw [hpt]
        _ = cNat d' counts k * tierW d' counts b (k + 1) := by simp
    rw [hblock, tierS_succ]
    have hge := tierS_ge_b d' counts b k
    omega

/-- Active weight of ANY balanced mask `balMask side` is identically `balWeight = 2 + S_{d'}`. -/
lemma activeWeight_balMask (side : ℕ → Bool) :
    activeWeight (buyerWeight d' counts b) (balMask d' counts b side) = balWeight d' counts b := by
  let U := totalPairs d' counts
  let n₁ := lowCount d' counts b
  let N := totBuyers d' counts b
  -- Split Fin N into {i < b+2}, {b+2}, {b+3 ≤ i < n₁}, {n₁ ≤ i < N}.
  have hsum : activeWeight (buyerWeight d' counts b) (balMask d' counts b side) =
      ∑ i ∈ Finset.range N,
        if h : i < N then
          if balMask d' counts b side ⟨i, h⟩ then buyerWeight d' counts b ⟨i, h⟩ else 0
        else 0 := by
    unfold activeWeight
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hsum]
  have hN : N = (b + 2) + 1 + U + U := by unfold N totBuyers lowCount U; omega
  have hrange : Finset.range N = Finset.range ((b + 2) + 1 + U + U) := by rw [hN]
  rw [hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have hpart1 : ∑ i ∈ Finset.range (b + 2),
      (if h : i < N then
        if balMask d' counts b side ⟨i, h⟩ then buyerWeight d' counts b ⟨i, h⟩ else 0 else 0) = b + 2 := by
    calc _ = ∑ _i ∈ Finset.range (b + 2), 1 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < b + 2 := Finset.mem_range.mp hi
          have hltN : i < N := by omega
          simp [hltN, balMask, buyerWeight, hilt]
      _ = b + 2 := by simp
  have hpart2 : ∑ x ∈ Finset.range 1,
      (if h : (b + 2) + x < N then
        if balMask d' counts b side ⟨(b + 2) + x, h⟩ then buyerWeight d' counts b ⟨(b + 2) + x, h⟩ else 0 else 0) = 0 := by
    simp [balMask]
  have hpart34 :
      (∑ x ∈ Finset.range U,
        if h : (b + 2) + 1 + x < N then
          if balMask d' counts b side ⟨(b + 2) + 1 + x, h⟩ then buyerWeight d' counts b ⟨(b + 2) + 1 + x, h⟩ else 0 else 0) +
      (∑ x ∈ Finset.range U,
        if h : (b + 2) + 1 + U + x < N then
          if balMask d' counts b side ⟨(b + 2) + 1 + U + x, h⟩ then buyerWeight d' counts b ⟨(b + 2) + 1 + U + x, h⟩ else 0 else 0) =
      ∑ x ∈ Finset.range U, tierW d' counts b (pairTier d' counts x + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxU : x < U := Finset.mem_range.mp hx
    have hlt1 : (b + 2) + 1 + x < N := by omega
    have hlt2 : (b + 2) + 1 + U + x < N := by omega
    have hsub1 : (b + 2) + 1 + x - (b + 3) = x := by omega
    have hsub2 : (b + 2) + 1 + U + x - lowCount d' counts b = x := by unfold lowCount U; omega
    have hlt_low1 : (b + 2) + 1 + x < lowCount d' counts b := by unfold lowCount; omega
    have hnot_low2 : ¬ ((b + 2) + 1 + U + x < lowCount d' counts b) := by unfold lowCount; omega
    simp only [hlt1, hlt2, ↓reduceDIte, balMask, buyerWeight, hsub1, hsub2, hlt_low1, hnot_low2,
      show ¬ ((b + 2) + 1 + x < b + 2) by omega,
      show ¬ ((b + 2) + 1 + x = b + 2) by omega,
      show ¬ ((b + 2) + 1 + U + x < b + 2) by omega,
      show ¬ ((b + 2) + 1 + U + x = b + 2) by omega, ↓reduceIte]
    cases side x <;> simp
  rw [hpart1, hpart2, add_zero, add_assoc, hpart34]
  have hps := pair_weights_sum d' counts b d' (le_refl d')
  have hge := tierS_ge_b d' counts b d'
  unfold balWeight U totalPairs
  omega

/-- Generic helper: deactivate a list of distinct currently active non-permanent buyers one by one. -/
def deactivateList {n : ℕ} (xs : List (Fin n)) : List (Fin n × Bool) :=
  xs.map fun i => (i, false)

/-- Generic helper: activate a list of distinct currently inactive non-permanent buyers one by one. -/
def activateList {n : ℕ} (xs : List (Fin n)) : List (Fin n × Bool) :=
  xs.map fun i => (i, true)

lemma deactivateList_nil {n : ℕ} : deactivateList ([] : List (Fin n)) = [] := rfl
lemma deactivateList_cons {n : ℕ} (x : Fin n) (rest : List (Fin n)) :
    deactivateList (x :: rest) = (x, false) :: deactivateList rest := rfl
lemma activateList_nil {n : ℕ} : activateList ([] : List (Fin n)) = [] := rfl
lemma activateList_cons {n : ℕ} (x : Fin n) (rest : List (Fin n)) :
    activateList (x :: rest) = (x, true) :: activateList rest := rfl

lemma sum_weights_nodup {n : ℕ} (w : Fin n → ℕ) (xs : List (Fin n)) (hnd : xs.Nodup)
    (on : Fin n → Bool) (hon : ∀ i ∈ xs, on i = true) :
    activeWeight w (runFlips on (deactivateList xs)) + (xs.map w).sum = activeWeight w on := by
  induction xs generalizing on with
  | nil => simp [deactivateList_nil, runFlips]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx : on x = true := hon x (List.mem_cons_self ..)
    have hrest : ∀ i ∈ rest, Function.update on x false i = true := fun i hi => by
      have hne : i ≠ x := fun heq => hnd.1 (heq ▸ hi)
      rw [Function.update_of_ne hne]
      exact hon i (List.mem_cons_of_mem x hi)
    have hstep : activeWeight w (Function.update on x false) + w x = activeWeight w on := by
      unfold activeWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun j => if on j then w j else 0) (Finset.mem_univ x)]
      have hcongr : ∑ j ∈ Finset.univ.erase x, (if Function.update on x false j then w j else 0) =
          ∑ j ∈ Finset.univ.erase x, (if on j then w j else 0) :=
        Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]
      simp [hx]
      ring
    simp only [deactivateList_cons, List.map_cons, runFlips_cons, List.sum_cons]
    have hih := ih hnd.2 (Function.update on x false) hrest
    omega

lemma sum_weights_activate_nodup {n : ℕ} (w : Fin n → ℕ) (xs : List (Fin n)) (hnd : xs.Nodup)
    (on : Fin n → Bool) (hoff : ∀ i ∈ xs, on i = false) :
    activeWeight w (runFlips on (activateList xs)) = activeWeight w on + (xs.map w).sum := by
  induction xs generalizing on with
  | nil => simp [activateList_nil, runFlips]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx : on x = false := hoff x (List.mem_cons_self ..)
    have hrest : ∀ i ∈ rest, Function.update on x true i = false := fun i hi => by
      have hne : i ≠ x := fun heq => hnd.1 (heq ▸ hi)
      rw [Function.update_of_ne hne]
      exact hoff i (List.mem_cons_of_mem x hi)
    have hstep : activeWeight w (Function.update on x true) = activeWeight w on + w x := by
      unfold activeWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun j => if on j then w j else 0) (Finset.mem_univ x)]
      have hcongr : ∑ j ∈ Finset.univ.erase x, (if Function.update on x true j then w j else 0) =
          ∑ j ∈ Finset.univ.erase x, (if on j then w j else 0) :=
        Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]
      simp [hx]
      ring
    simp only [activateList_cons, List.map_cons, runFlips_cons, List.sum_cons]
    have hih := ih hnd.2 (Function.update on x true) hrest
    omega

lemma validFlips_deactivateList {n : ℕ} {w val : Fin n → ℕ} {i₁ i₂ : Fin n}
    (xs : List (Fin n)) (hnd : xs.Nodup) (on : Fin n → Bool)
    (h1 : on i₁ = true) (h2 : on i₂ = true)
    (hnp1 : ∀ i ∈ xs, i ≠ i₁) (hnp2 : ∀ i ∈ xs, i ≠ i₂)
    (hon : ∀ i ∈ xs, on i = true)
    (hbound : ∀ i ∈ xs, val i + (xs.map w).sum < activeWeight w on) :
    ValidFlips w val i₁ i₂ on (deactivateList xs) ∧
    (∀ a : ℕ, (a < activeWeight w on - (xs.map w).sum ∨ activeWeight w on ≤ a) →
      flipUp w a on (deactivateList xs) = 0 ∧ flipDown w a on (deactivateList xs) = 0) ∧
    (∀ P : ℕ → Prop, (∀ W : ℕ, activeWeight w on - (xs.map w).sum ≤ W → W ≤ activeWeight w on → P W) →
      FlipsAllMasks (fun m => P (activeWeight w m)) on (deactivateList xs)) := by
  induction xs generalizing on with
  | nil =>
    refine ⟨⟨h1, h2⟩, fun a _ => ⟨rfl, rfl⟩, fun P hP => hP _ (by simp) (le_refl _)⟩
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx_on : on x = true := hon x (List.mem_cons_self ..)
    have hx1 : x ≠ i₁ := hnp1 x (List.mem_cons_self ..)
    have hx2 : x ≠ i₂ := hnp2 x (List.mem_cons_self ..)
    let on' := Function.update on x false
    have hW' : activeWeight w on' + w x = activeWeight w on := by
      unfold activeWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun j => if on j then w j else 0) (Finset.mem_univ x)]
      have hcongr : ∑ j ∈ Finset.univ.erase x, (if on' j then w j else 0) =
          ∑ j ∈ Finset.univ.erase x, (if on j then w j else 0) :=
        Finset.sum_congr rfl fun j hj => by simp [on', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]; simp [on', hx_on]; ring
    have hx_val : val x < activeWeight w on := by
      have hb := hbound x (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons] at hb
      omega
    have h1' : on' i₁ = true := by simp [on', Function.update_of_ne hx1.symm, h1]
    have h2' : on' i₂ = true := by simp [on', Function.update_of_ne hx2.symm, h2]
    have hrest_on : ∀ i ∈ rest, on' i = true := fun i hi => by
      have hne : i ≠ x := fun heq => hnd.1 (heq ▸ hi)
      dsimp only [on']; rw [Function.update_of_ne hne]
      exact hon i (List.mem_cons_of_mem x hi)
    have hrest_bd : ∀ i ∈ rest, val i + (rest.map w).sum < activeWeight w on' := fun i hi => by
      have hb := hbound i (List.mem_cons_of_mem x hi)
      simp only [List.map_cons, List.sum_cons] at hb
      omega
    obtain ⟨hv_rest, hcr_rest, hmask_rest⟩ :=
      ih hnd.2 on' h1' h2' (fun i hi => hnp1 i (List.mem_cons_of_mem x hi))
        (fun i hi => hnp2 i (List.mem_cons_of_mem x hi)) hrest_on hrest_bd
    refine ⟨?_, ?_, ?_⟩
    · rw [deactivateList_cons]
      refine ⟨h1, h2, hx1, hx2, by simp [hx_on], (fun h => by cases h), fun _ => hx_val, hv_rest⟩
    · intro a ha
      simp only [List.map_cons, List.sum_cons] at ha
      have ha' : a < activeWeight w on' - (rest.map w).sum ∨ activeWeight w on' ≤ a := by
        rcases ha with h | h <;> [left; right] <;> omega
      obtain ⟨hu_r, hd_r⟩ := hcr_rest a ha'
      simp only [deactivateList_cons, flipUp, flipDown]
      have hstep_u : ¬ (activeWeight w on ≤ a ∧ a < activeWeight w on') := by omega
      have hstep_d : ¬ (activeWeight w on' ≤ a ∧ a < activeWeight w on) := by
        rcases ha with h | h <;> omega
      change ((if activeWeight w on ≤ a ∧ a < activeWeight w on' then 1 else 0) +
        flipUp w a on' (deactivateList rest) = 0) ∧
        ((if activeWeight w on' ≤ a ∧ a < activeWeight w on then 1 else 0) +
        flipDown w a on' (deactivateList rest) = 0)
      simp [hstep_u, hstep_d, hu_r, hd_r]
    · intro P hP
      simp only [List.map_cons, List.sum_cons] at hP
      rw [deactivateList_cons]
      refine ⟨hP _ (by omega) (le_refl _), hmask_rest P fun W hW1 hW2 => hP W (by omega) (by omega)⟩

lemma validFlips_activateList {n : ℕ} {w val : Fin n → ℕ} {i₁ i₂ : Fin n}
    (xs : List (Fin n)) (hnd : xs.Nodup) (on : Fin n → Bool)
    (h1 : on i₁ = true) (h2 : on i₂ = true)
    (hnp1 : ∀ i ∈ xs, i ≠ i₁) (hnp2 : ∀ i ∈ xs, i ≠ i₂)
    (hoff : ∀ i ∈ xs, on i = false)
    (hbound : ∀ i ∈ xs, activeWeight w on + (xs.map w).sum < val i) :
    ValidFlips w val i₁ i₂ on (activateList xs) ∧
    (∀ a : ℕ, (a < activeWeight w on ∨ activeWeight w on + (xs.map w).sum ≤ a) →
      flipUp w a on (activateList xs) = 0 ∧ flipDown w a on (activateList xs) = 0) ∧
    (∀ P : ℕ → Prop, (∀ W : ℕ, activeWeight w on ≤ W → W ≤ activeWeight w on + (xs.map w).sum → P W) →
      FlipsAllMasks (fun m => P (activeWeight w m)) on (activateList xs)) := by
  induction xs generalizing on with
  | nil =>
    refine ⟨⟨h1, h2⟩, fun a _ => ⟨rfl, rfl⟩, fun P hP => hP _ (le_refl _) (by simp)⟩
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx_off : on x = false := hoff x (List.mem_cons_self ..)
    have hx1 : x ≠ i₁ := hnp1 x (List.mem_cons_self ..)
    have hx2 : x ≠ i₂ := hnp2 x (List.mem_cons_self ..)
    let on' := Function.update on x true
    have hW' : activeWeight w on' = activeWeight w on + w x := by
      unfold activeWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun j => if on j then w j else 0) (Finset.mem_univ x)]
      have hcongr : ∑ j ∈ Finset.univ.erase x, (if on' j then w j else 0) =
          ∑ j ∈ Finset.univ.erase x, (if on j then w j else 0) :=
        Finset.sum_congr rfl fun j hj => by simp [on', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]; simp [on', hx_off]; ring
    have hx_val : activeWeight w on + w x < val x := by
      have hb := hbound x (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons] at hb
      omega
    have h1' : on' i₁ = true := by simp [on', Function.update_of_ne hx1.symm, h1]
    have h2' : on' i₂ = true := by simp [on', Function.update_of_ne hx2.symm, h2]
    have hrest_off : ∀ i ∈ rest, on' i = false := fun i hi => by
      have hne : i ≠ x := fun heq => hnd.1 (heq ▸ hi)
      dsimp only [on']; rw [Function.update_of_ne hne]
      exact hoff i (List.mem_cons_of_mem x hi)
    have hrest_bd : ∀ i ∈ rest, activeWeight w on' + (rest.map w).sum < val i := fun i hi => by
      have hb := hbound i (List.mem_cons_of_mem x hi)
      simp only [List.map_cons, List.sum_cons] at hb
      omega
    obtain ⟨hv_rest, hcr_rest, hmask_rest⟩ :=
      ih hnd.2 on' h1' h2' (fun i hi => hnp1 i (List.mem_cons_of_mem x hi))
        (fun i hi => hnp2 i (List.mem_cons_of_mem x hi)) hrest_off hrest_bd
    refine ⟨?_, ?_, ?_⟩
    · rw [activateList_cons]
      refine ⟨h1, h2, hx1, hx2, by simp [hx_off], (fun _ => hx_val), (fun h => by cases h), hv_rest⟩
    · intro a ha
      simp only [List.map_cons, List.sum_cons] at ha
      have ha' : a < activeWeight w on' ∨ activeWeight w on' + (rest.map w).sum ≤ a := by
        rcases ha with h | h <;> [left; right] <;> omega
      obtain ⟨hu_r, hd_r⟩ := hcr_rest a ha'
      simp only [activateList_cons, flipUp, flipDown]
      have hstep_u : ¬ (activeWeight w on ≤ a ∧ a < activeWeight w on') := by
        rcases ha with h | h <;> omega
      have hstep_d : ¬ (activeWeight w on' ≤ a ∧ a < activeWeight w on) := by omega
      change ((if activeWeight w on ≤ a ∧ a < activeWeight w on' then 1 else 0) +
        flipUp w a on' (activateList rest) = 0) ∧
        ((if activeWeight w on' ≤ a ∧ a < activeWeight w on then 1 else 0) +
        flipDown w a on' (activateList rest) = 0)
      simp [hstep_u, hstep_d, hu_r, hd_r]
    · intro P hP
      simp only [List.map_cons, List.sum_cons] at hP
      rw [activateList_cons]
      refine ⟨hP _ (le_refl _) (by omega), hmask_rest P fun W hW1 hW2 => hP W (by omega) (by omega)⟩

lemma runFlips_deactivateList {n : ℕ} (xs : List (Fin n)) (on : Fin n → Bool) (i : Fin n) :
    runFlips on (deactivateList xs) i = if i ∈ xs then false else on i := by
  induction xs generalizing on with
  | nil => simp [deactivateList_nil, runFlips]
  | cons x rest ih =>
    simp only [deactivateList_cons, runFlips_cons, ih, List.mem_cons]
    by_cases hrest : i ∈ rest
    · simp [hrest]
    · by_cases hx : i = x
      · subst hx; simp [hrest]
      · simp [hrest, hx]

lemma runFlips_activateList {n : ℕ} (xs : List (Fin n)) (on : Fin n → Bool) (i : Fin n) :
    runFlips on (activateList xs) i = if i ∈ xs then true else on i := by
  induction xs generalizing on with
  | nil => simp [activateList_nil, runFlips]
  | cons x rest ih =>
    simp only [activateList_cons, runFlips_cons, ih, List.mem_cons]
    by_cases hrest : i ∈ rest
    · simp [hrest]
    · by_cases hx : i = x
      · subst hx; simp [hrest]
      · simp [hrest, hx]

lemma flipDecs_deactivateList {n : ℕ} (xs : List (Fin n)) (hnd : xs.Nodup) (i : Fin n) :
    flipDecs i (deactivateList xs) = if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [flipDecs, deactivateList_nil]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rw [deactivateList_cons]
    change (List.countP (fun p => decide (p.1 = i ∧ p.2 = false)) ((x, false) :: deactivateList rest)) = _
    rw [List.countP_cons]
    have hih : List.countP (fun p => decide (p.1 = i ∧ p.2 = false)) (deactivateList rest) =
        if i ∈ rest then 1 else 0 := ih hnd.2
    simp only [hih, List.mem_cons]
    by_cases hx : i = x
    · subst hx; simp [hnd.1]
    · have hne : x ≠ i := Ne.symm hx
      simp [hne, hx]

lemma flipDecs_activateList {n : ℕ} (xs : List (Fin n)) (i : Fin n) :
    flipDecs i (activateList xs) = 0 := by
  induction xs with
  | nil => simp [flipDecs, activateList_nil]
  | cons x rest ih =>
    rw [activateList_cons]
    change List.countP (fun p => decide (p.1 = i ∧ p.2 = false)) ((x, true) :: activateList rest) = 0
    rw [List.countP_cons]
    have hih : List.countP (fun p => decide (p.1 = i ∧ p.2 = false)) (activateList rest) = 0 := ih
    rw [hih]; simp

/-- Lists of bottom, lower-right, and lower-left buyers up to tier `j ≤ d'`. -/
def botList : List (Fin (totBuyers d' counts b)) :=
  (List.finRange b).map (botIdx d' counts b)

def lowerRightList (j : ℕ) (hj : j ≤ d') : List (Fin (totBuyers d' counts b)) :=
  (List.finRange (cPref d' counts j)).map fun p =>
    rightIdx d' counts b p.val (lt_of_lt_of_le p.isLt (cPref_mono d' counts hj))

def lowerLeftList (j : ℕ) (hj : j ≤ d') : List (Fin (totBuyers d' counts b)) :=
  (List.finRange (cPref d' counts j)).map fun p =>
    leftIdx d' counts b p.val (lt_of_lt_of_le p.isLt (cPref_mono d' counts hj))

def step2List (j : ℕ) (hj : j ≤ d') : List (Fin (totBuyers d' counts b)) :=
  botList d' counts b ++ lowerRightList d' counts b j hj

def step4List (j : ℕ) (hj : j ≤ d') : List (Fin (totBuyers d' counts b)) :=
  botList d' counts b ++ lowerLeftList d' counts b j hj

lemma mem_botList_iff (i : Fin (totBuyers d' counts b)) :
    i ∈ botList d' counts b ↔ 2 ≤ i.val ∧ i.val < b + 2 := by
  unfold botList botIdx
  simp only [List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨u, hu⟩; have := u.isLt; omega
  · intro ⟨h1, h2⟩; exact ⟨⟨i.val - 2, by omega⟩, by dsimp only; omega⟩

lemma mem_lowerRightList_iff (j : ℕ) (hj : j ≤ d') (i : Fin (totBuyers d' counts b)) :
    i ∈ lowerRightList d' counts b j hj ↔
      lowCount d' counts b ≤ i.val ∧ i.val < lowCount d' counts b + cPref d' counts j := by
  unfold lowerRightList rightIdx
  simp only [List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨p, hp⟩; have := p.isLt; omega
  · intro ⟨h1, h2⟩; exact ⟨⟨i.val - lowCount d' counts b, by omega⟩, by dsimp only; omega⟩

lemma mem_lowerLeftList_iff (j : ℕ) (hj : j ≤ d') (i : Fin (totBuyers d' counts b)) :
    i ∈ lowerLeftList d' counts b j hj ↔
      b + 3 ≤ i.val ∧ i.val < b + 3 + cPref d' counts j := by
  unfold lowerLeftList leftIdx
  simp only [List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨p, hp⟩; have := p.isLt; omega
  · intro ⟨h1, h2⟩; exact ⟨⟨i.val - (b + 3), by omega⟩, by dsimp only; omega⟩

lemma nodup_step2List (j : ℕ) (hj : j ≤ d') : (step2List d' counts b j hj).Nodup := by
  unfold step2List
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_finRange b).map fun u v h => Fin.ext (by simp [botIdx, Fin.ext_iff] at h; omega)
  · exact (List.nodup_finRange _).map fun u v h => Fin.ext (by simp [rightIdx, Fin.ext_iff] at h; omega)
  · intro x hx y hy heq
    subst heq
    rw [mem_botList_iff] at hx
    rw [mem_lowerRightList_iff] at hy
    unfold lowCount at hy
    omega

lemma nodup_step4List (j : ℕ) (hj : j ≤ d') : (step4List d' counts b j hj).Nodup := by
  unfold step4List
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_finRange b).map fun u v h => Fin.ext (by simp [botIdx, Fin.ext_iff] at h; omega)
  · exact (List.nodup_finRange _).map fun u v h => Fin.ext (by simp [leftIdx, Fin.ext_iff] at h; omega)
  · intro x hx y hy heq
    subst heq
    rw [mem_botList_iff] at hx
    rw [mem_lowerLeftList_iff] at hy
    omega

lemma sum_weights_botList :
    ((botList d' counts b).map (buyerWeight d' counts b)).sum = b := by
  unfold botList
  rw [List.map_map]
  have h1 : (List.finRange b).map (buyerWeight d' counts b ∘ botIdx d' counts b) =
      (List.finRange b).map (fun _ => 1) := by
    refine List.map_congr_left fun u _ => ?_
    simp [buyerWeight, botIdx, show 2 + u.val < b + 2 by have := u.isLt; omega]
  rw [h1]
  simp

lemma sum_weights_lowerRightList (j : ℕ) (hj : j ≤ d') :
    ((lowerRightList d' counts b j hj).map (buyerWeight d' counts b)).sum = tierS d' counts b j - b := by
  unfold lowerRightList
  rw [List.map_map]
  have h1 : ∀ p : Fin (cPref d' counts j),
      buyerWeight d' counts b (rightIdx d' counts b p.val (lt_of_lt_of_le p.isLt (cPref_mono d' counts hj))) =
      tierW d' counts b (pairTier d' counts p.val + 1) := by
    intro p
    unfold buyerWeight rightIdx lowCount
    have hnot1 : ¬ (b + 3 + totalPairs d' counts + p.val < b + 2) := by omega
    have hnot2 : ¬ (b + 3 + totalPairs d' counts + p.val = b + 2) := by omega
    have hnot3 : ¬ (b + 3 + totalPairs d' counts + p.val < b + 3 + totalPairs d' counts) := by omega
    have hsub : b + 3 + totalPairs d' counts + p.val - (b + 3 + totalPairs d' counts) = p.val := by omega
    simp [hnot1, hnot2, hnot3, hsub]
  have h2 : ((List.finRange (cPref d' counts j)).map
      (fun p => tierW d' counts b (pairTier d' counts p.val + 1))).sum =
      ∑ p ∈ Finset.range (cPref d' counts j), tierW d' counts b (pairTier d' counts p + 1) := by
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_def]
  calc _ = ((List.finRange (cPref d' counts j)).map
            (fun p => tierW d' counts b (pairTier d' counts p.val + 1))).sum := by
          congr 1; exact List.map_congr_left fun p _ => h1 p
    _ = ∑ p ∈ Finset.range (cPref d' counts j), tierW d' counts b (pairTier d' counts p + 1) := h2
    _ = tierS d' counts b j - b := pair_weights_sum d' counts b j hj

lemma sum_weights_lowerLeftList (j : ℕ) (hj : j ≤ d') :
    ((lowerLeftList d' counts b j hj).map (buyerWeight d' counts b)).sum = tierS d' counts b j - b := by
  unfold lowerLeftList
  rw [List.map_map]
  have h1 : ∀ p : Fin (cPref d' counts j),
      buyerWeight d' counts b (leftIdx d' counts b p.val (lt_of_lt_of_le p.isLt (cPref_mono d' counts hj))) =
      tierW d' counts b (pairTier d' counts p.val + 1) := by
    intro p
    have hpU : p.val < totalPairs d' counts := lt_of_lt_of_le p.isLt (cPref_mono d' counts hj)
    unfold buyerWeight leftIdx lowCount
    have hnot1 : ¬ (b + 3 + p.val < b + 2) := by omega
    have hnot2 : ¬ (b + 3 + p.val = b + 2) := by omega
    have hlt3 : b + 3 + p.val < b + 3 + totalPairs d' counts := by omega
    have hsub : b + 3 + p.val - (b + 3) = p.val := by omega
    simp [hnot1, hnot2, hlt3, hsub]
  have h2 : ((List.finRange (cPref d' counts j)).map
      (fun p => tierW d' counts b (pairTier d' counts p.val + 1))).sum =
      ∑ p ∈ Finset.range (cPref d' counts j), tierW d' counts b (pairTier d' counts p + 1) := by
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_def]
  calc _ = ((List.finRange (cPref d' counts j)).map
            (fun p => tierW d' counts b (pairTier d' counts p.val + 1))).sum := by
          congr 1; exact List.map_congr_left fun p _ => h1 p
    _ = ∑ p ∈ Finset.range (cPref d' counts j), tierW d' counts b (pairTier d' counts p + 1) := h2
    _ = tierS d' counts b j - b := pair_weights_sum d' counts b j hj

lemma sum_weights_step2List (j : ℕ) (hj : j ≤ d') :
    ((step2List d' counts b j hj).map (buyerWeight d' counts b)).sum = tierS d' counts b j := by
  unfold step2List
  rw [List.map_append, List.sum_append, sum_weights_botList, sum_weights_lowerRightList d' counts b j hj]
  have := tierS_ge_b d' counts b j
  omega

lemma sum_weights_step4List (j : ℕ) (hj : j ≤ d') :
    ((step4List d' counts b j hj).map (buyerWeight d' counts b)).sum = tierS d' counts b j := by
  unfold step4List
  rw [List.map_append, List.sum_append, sum_weights_botList, sum_weights_lowerLeftList d' counts b j hj]
  have := tierS_ge_b d' counts b j
  omega

/-- Suffix product `∏_{k ≤ r < j} (1 + cNat r)`. -/
def sufProd (k j : ℕ) : ℕ :=
  ∏ r ∈ Finset.Ico k j, (1 + cNat d' counts r)

lemma sufProd_pos (k j : ℕ) : 1 ≤ sufProd d' counts k j := by
  unfold sufProd
  exact Finset.one_le_prod fun _ _ => Nat.le_add_right 1 _

lemma sufProd_self (k : ℕ) : sufProd d' counts k k = 1 := by
  simp [sufProd]

lemma sufProd_of_ge {k j : ℕ} (h : j ≤ k) : sufProd d' counts k j = 1 := by
  unfold sufProd
  rw [Finset.Ico_eq_empty (not_lt.mpr h)]
  simp

lemma sufProd_succ_right {k j : ℕ} (h : k ≤ j) :
    sufProd d' counts k (j + 1) = (1 + cNat d' counts j) * sufProd d' counts k j := by
  unfold sufProd
  rw [Finset.prod_Ico_succ_top h, mul_comm]

/-- Recursive Section 5 move sequence of order `j ≤ d'`. -/
def orderSteps : (j : ℕ) → (j ≤ d') → List (Fin (totBuyers d' counts b) × Bool)
  | 0, _ => []
  | j + 1, hjp1 =>
      let recCall := orderSteps j (Nat.le_of_succ_le hjp1)
      let oneIter : (u : ℕ) → (u < cNat d' counts j) → List (Fin (totBuyers d' counts b) × Bool) :=
        fun u hu =>
          let p := cPref d' counts j + u
          have hp : p < totalPairs d' counts :=
            lt_of_lt_of_le (by show cPref d' counts j + u < cPref d' counts (j + 1); rw [cPref]; omega)
              (cPref_mono d' counts hjp1)
          [(rightIdx d' counts b p hp, true)] ++
          deactivateList (step2List d' counts b j (Nat.le_of_succ_le hjp1)) ++
          [(leftIdx d' counts b p hp, false)] ++
          activateList (step4List d' counts b j (Nat.le_of_succ_le hjp1)) ++
          recCall
      recCall ++ ((List.finRange (cNat d' counts j)).flatMap fun u => oneIter u.val u.isLt)

/-- Side-flipping helper: flips pairs `< cPref j` to `true`, leaving `≥ cPref j` unchanged. -/
def setSideBelow (k : ℕ) (side : ℕ → Bool) : ℕ → Bool :=
  fun p => if p < k then true else side p

lemma setSideBelow_zero (side : ℕ → Bool) : setSideBelow 0 side = side := by
  funext p; simp [setSideBelow]

/-- Main inductive invariant of `orderSteps j hj`. -/
lemma orderSteps_spec (hb : 1 ≤ b) (j : ℕ) (hj : j ≤ d') :
    ∀ side : ℕ → Bool, (∀ p < cPref d' counts j, side p = false) →
      let w := buyerWeight d' counts b
      let val := buyerValNat d' counts b
      let on₀ := balMask d' counts b side
      let steps := orderSteps d' counts b j hj
      ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) on₀ steps ∧
      runFlips on₀ steps = balMask d' counts b (setSideBelow (cPref d' counts j) side) ∧
      (∀ i ≤ d', flipUp w (tierValNat d' counts b i) on₀ steps = sufProd d' counts i j - 1) ∧
      (∀ i ≤ d', flipDown w (tierValNat d' counts b i) on₀ steps = sufProd d' counts i j - 1) ∧
      (∀ u : Fin b, flipDecs (botIdx d' counts b u) steps = sufProd d' counts 0 j - 1) ∧
      (∀ (p : ℕ) (hp : p < totalPairs d' counts),
        flipDecs (rightIdx d' counts b p hp) steps =
          if pairTier d' counts p < j then sufProd d' counts (pairTier d' counts p + 1) j - 1 else 0) ∧
      FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) on₀ steps := by
  induction j with
  | zero =>
    intro side _
    simp only [orderSteps, cPref, Nat.not_lt_zero, ↓reduceIte]
    refine ⟨⟨by simp [balMask, perm0Idx], by simp [balMask, perm1Idx]⟩, rfl,
      fun i _ => by simp [flipUp, sufProd_of_ge d' counts (Nat.zero_le i)],
      fun i _ => by simp [flipDown, sufProd_of_ge d' counts (Nat.zero_le i)],
      fun u => by simp [flipDecs, sufProd_self],
      fun p _ => by simp [flipDecs],
      fun i _ => ?_⟩
    rw [activeWeight_balMask]
    unfold tierValNat; omega
  | succ j ih =>
    intro side hside
    have hj_le : j ≤ d' := Nat.le_of_succ_le hj
    have hjd' : j < d' := hj
    let w := buyerWeight d' counts b
    let val := buyerValNat d' counts b
    let recCall := orderSteps d' counts b j hj_le
    let oneIter : (u : ℕ) → (u < cNat d' counts j) → List (Fin (totBuyers d' counts b) × Bool) :=
      fun u hu =>
        let p := cPref d' counts j + u
        have hp : p < totalPairs d' counts :=
          lt_of_lt_of_le (by show cPref d' counts j + u < cPref d' counts (j + 1); rw [cPref]; omega)
            (cPref_mono d' counts hj)
        [(rightIdx d' counts b p hp, true)] ++
        deactivateList (step2List d' counts b j hj_le) ++
        [(leftIdx d' counts b p hp, false)] ++
        activateList (step4List d' counts b j hj_le) ++
        recCall
    -- 1. First call `recCall` from `balMask side`.
    have hside_j : ∀ p < cPref d' counts j, side p = false := fun p hp =>
      hside p (lt_of_lt_of_le hp (by rw [cPref]; omega))
    obtain ⟨hv0, hend0, hup0, hdn0, hbot0, hrt0, hsep0⟩ := ih hj_le side hside_j
    -- 2. Single-iteration lemma for pair `p = cPref j + u` starting from `balMask sCur`
    --    where `sCur p' = true` for `p' < cPref j` and `sCur p = false`.
    have hone : ∀ (u : ℕ) (hu : u < cNat d' counts j) (sCur : ℕ → Bool),
        (∀ p' < cPref d' counts j, sCur p' = true) → sCur (cPref d' counts j + u) = false →
        let p := cPref d' counts j + u
        let onS := balMask d' counts b sCur
        let it := oneIter u hu
        ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) onS it ∧
        runFlips onS it = balMask d' counts b (Function.update sCur p true) ∧
        (∀ i ≤ d', flipUp w (tierValNat d' counts b i) onS it =
          if i ≤ j then sufProd d' counts i j else 0) ∧
        (∀ i ≤ d', flipDown w (tierValNat d' counts b i) onS it =
          if i ≤ j then sufProd d' counts i j else 0) ∧
        (∀ v : Fin b, flipDecs (botIdx d' counts b v) it = sufProd d' counts 0 j) ∧
        (∀ (q : ℕ) (hq : q < totalPairs d' counts),
          flipDecs (rightIdx d' counts b q hq) it =
            if pairTier d' counts q < j then sufProd d' counts (pairTier d' counts q + 1) j else 0) ∧
        FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) onS it := by
      intro u hu sCur hsCur_lo hsCur_p
      let p := cPref d' counts j + u
      have hp : p < totalPairs d' counts :=
        lt_of_lt_of_le (by show cPref d' counts j + u < cPref d' counts (j + 1); rw [cPref]; omega)
          (cPref_mono d' counts hj)
      have hpt_p : pairTier d' counts p = j :=
        ((pairTier_eq_iff d' counts hjd').mpr ⟨Nat.le_add_right _ _, by rw [cPref]; omega⟩).2
      let rI := rightIdx d' counts b p hp
      let lI := leftIdx d' counts b p hp
      let onS := balMask d' counts b sCur
      have hw_rI : w rI = tierW d' counts b (j + 1) := by
        unfold w buyerWeight rI rightIdx lowCount
        simp [show ¬ (b + 3 + totalPairs d' counts + p < b + 2) by omega,
          show ¬ (b + 3 + totalPairs d' counts + p = b + 2) by omega,
          show ¬ (b + 3 + totalPairs d' counts + p < b + 3 + totalPairs d' counts) by omega,
          show b + 3 + totalPairs d' counts + p - (b + 3 + totalPairs d' counts) = p by omega, hpt_p]
      have hw_lI : w lI = tierW d' counts b (j + 1) := by
        unfold w buyerWeight lI leftIdx lowCount
        simp [show ¬ (b + 3 + p < b + 2) by omega,
          show ¬ (b + 3 + p = b + 2) by omega,
          show b + 3 + p < b + 3 + totalPairs d' counts by omega,
          show b + 3 + p - (b + 3) = p by omega, hpt_p]
      have hval_rI : val rI = tierValNat d' counts b (j + 1) := by
        unfold val buyerValNat rI rightIdx lowCount
        simp [show ¬ (b + 3 + totalPairs d' counts + p < b + 3 + totalPairs d' counts) by omega,
          show b + 3 + totalPairs d' counts + p - (b + 3 + totalPairs d' counts) = p by omega, hpt_p]
      have hval_lI : val lI = tierValNat d' counts b 0 := by
        unfold val buyerValNat lI leftIdx lowCount
        simp [show b + 3 + p < b + 3 + totalPairs d' counts by omega]
      have hWS : activeWeight w onS = balWeight d' counts b := activeWeight_balMask d' counts b sCur
      -- Step 1: activate rI.
      let on1 := Function.update onS rI true
      have hrI_off : onS rI = false := by
        unfold onS balMask rI rightIdx lowCount
        simp [show ¬ (b + 3 + totalPairs d' counts + p < b + 2) by omega,
          show ¬ (b + 3 + totalPairs d' counts + p = b + 2) by omega,
          show ¬ (b + 3 + totalPairs d' counts + p < b + 3 + totalPairs d' counts) by omega,
          show b + 3 + totalPairs d' counts + p - (b + 3 + totalPairs d' counts) = p by omega, p, hsCur_p]
      have hW1 : activeWeight w on1 = balWeight d' counts b + tierW d' counts b (j + 1) := by
        rw [← hWS, ← hw_rI]
        unfold activeWeight
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rI),
            ← Finset.add_sum_erase _ (fun q => if onS q then w q else 0) (Finset.mem_univ rI)]
        have hcongr : ∑ q ∈ Finset.univ.erase rI, (if on1 q then w q else 0) =
            ∑ q ∈ Finset.univ.erase rI, (if onS q then w q else 0) :=
          Finset.sum_congr rfl fun q hq => by simp [on1, Function.update_of_ne (Finset.ne_of_mem_erase hq)]
        rw [hcongr]; simp [on1, hrI_off]; ring
      have hv1 : ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) onS [(rI, true)] := by
        refine ⟨by simp [onS, balMask, perm0Idx], by simp [onS, balMask, perm1Idx],
          by intro h; simp [rI, rightIdx, perm0Idx, lowCount, Fin.ext_iff] at h,
          by intro h; simp [rI, rightIdx, perm1Idx, lowCount, Fin.ext_iff] at h; omega,
          by simp [hrI_off],
          (fun _ => by rw [hWS, hw_rI, hval_rI]; unfold tierValNat; omega),
          (fun h => by cases h),
          ⟨by rw [Function.update_of_ne (show perm0Idx d' counts b ≠ rI by intro h; simp [rI, rightIdx, perm0Idx, lowCount, Fin.ext_iff] at h; omega)]; simp [onS, balMask, perm0Idx, show 0 < b + 2 by omega],
           by rw [Function.update_of_ne (show perm1Idx d' counts b ≠ rI by intro h; simp [rI, rightIdx, perm1Idx, lowCount, Fin.ext_iff] at h; omega)]; simp [onS, balMask, perm1Idx, show 1 < b + 2 by omega]⟩⟩
      -- Step 2: deactivate step2List j from on1.
      let s2 := step2List d' counts b j hj_le
      have h2_on : ∀ x ∈ s2, on1 x = true := by
        intro x hx
        unfold s2 step2List at hx
        rw [List.mem_append] at hx
        have hne_rI : x ≠ rI := by
          intro heq; subst heq
          rcases hx with h | h
          · rw [mem_botList_iff] at h; simp [rI, rightIdx, lowCount] at h; omega
          · rw [mem_lowerRightList_iff] at h; simp [rI, rightIdx, p] at h
        dsimp only [on1]; rw [Function.update_of_ne hne_rI]
        rcases hx with h | h
        · rw [mem_botList_iff] at h; simp [onS, balMask, h.2]
        · rw [mem_lowerRightList_iff] at h
          have hx1 : ¬ x.val < b + 2 := by unfold lowCount at h; omega
          have hx2 : ¬ x.val = b + 2 := by unfold lowCount at h; omega
          have hx3 : ¬ x.val < lowCount d' counts b := by omega
          simp only [onS, balMask, hx1, hx2, hx3, ↓reduceIte]
          exact hsCur_lo (x.val - lowCount d' counts b) (by omega)
      have h2_bd : ∀ x ∈ s2, val x + (s2.map w).sum < activeWeight w on1 := by
        intro x hx
        rw [sum_weights_step2List d' counts b j hj_le, hW1]
        have hx_val_le : val x ≤ tierValNat d' counts b j := by
          unfold s2 step2List at hx
          rw [List.mem_append] at hx
          rcases hx with h | h
          · rw [mem_botList_iff] at h
            have hlt : x.val < lowCount d' counts b := by unfold lowCount; omega
            unfold val buyerValNat; simp only [hlt, ↓reduceIte]
            exact (tierValNat_strictMono d' counts b).monotone (Nat.zero_le j)
          · rw [mem_lowerRightList_iff] at h
            have hnot : ¬ x.val < lowCount d' counts b := by omega
            unfold val buyerValNat; simp only [hnot, ↓reduceIte]
            have hlt_pref : x.val - lowCount d' counts b < cPref d' counts j := by omega
            have hpt_lt : pairTier d' counts (x.val - lowCount d' counts b) < j := by
              have hspec := pairTier_spec d' counts (lt_of_lt_of_le hlt_pref (cPref_mono d' counts hj_le))
              by_contra hge; push Not at hge
              have := cPref_mono d' counts hge
              omega
            exact (tierValNat_strictMono d' counts b).monotone hpt_lt
        have hws := tierW_succ d' counts b j
        unfold tierValNat at hx_val_le
        omega
      have h1p0 : on1 (perm0Idx d' counts b) = true := hv1.2.2.2.2.2.2.2.1
      have h1p1 : on1 (perm1Idx d' counts b) = true := hv1.2.2.2.2.2.2.2.2
      have h2_np0 : ∀ x ∈ s2, x ≠ perm0Idx d' counts b := fun x hx heq => by
        subst heq; unfold s2 step2List at hx; rw [List.mem_append] at hx
        rcases hx with h | h
        · rw [mem_botList_iff] at h; simp [perm0Idx] at h
        · rw [mem_lowerRightList_iff] at h; simp [perm0Idx, lowCount] at h
      have h2_np1 : ∀ x ∈ s2, x ≠ perm1Idx d' counts b := fun x hx heq => by
        subst heq; unfold s2 step2List at hx; rw [List.mem_append] at hx
        rcases hx with h | h
        · rw [mem_botList_iff] at h; simp [perm1Idx] at h
        · rw [mem_lowerRightList_iff] at h; simp [perm1Idx, lowCount] at h; omega
      obtain ⟨hv2, hcr2, hmask2⟩ := validFlips_deactivateList s2 (nodup_step2List d' counts b j hj_le)
        on1 h1p0 h1p1 h2_np0 h2_np1 h2_on h2_bd
      let on2 := runFlips on1 (deactivateList s2)
      have hW2 : activeWeight w on2 = balWeight d' counts b + tierW d' counts b j + 2 := by
        have hsum2 := sum_weights_nodup w s2 (nodup_step2List d' counts b j hj_le) on1 h2_on
        rw [sum_weights_step2List d' counts b j hj_le, hW1, tierW_succ] at hsum2
        change activeWeight w on2 + tierS d' counts b j = _ at hsum2
        omega
      -- Step 3: deactivate lI from on2.
      let on3 := Function.update on2 lI false
      have hlI_not_s2 : lI ∉ s2 := by
        unfold s2 step2List; rw [List.mem_append]; push Not
        refine ⟨?_, ?_⟩
        · rw [mem_botList_iff]; simp [lI, leftIdx]; omega
        · rw [mem_lowerRightList_iff]; simp [lI, leftIdx, lowCount]; omega
      have hlI_on2 : on2 lI = true := by
        change runFlips on1 (deactivateList s2) lI = true
        rw [runFlips_deactivateList]; simp only [hlI_not_s2, ↓reduceIte]
        have hne : lI ≠ rI := by intro h; simp [lI, leftIdx, rI, rightIdx, lowCount, Fin.ext_iff] at h; omega
        dsimp only [on1]; rw [Function.update_of_ne hne]
        unfold onS balMask lI leftIdx lowCount
        simp [show ¬ (b + 3 + p < b + 2) by omega,
          show ¬ (b + 3 + p = b + 2) by omega,
          show b + 3 + p < b + 3 + totalPairs d' counts by omega,
          show b + 3 + p - (b + 3) = p by omega, p, hsCur_p]
      have hW3 : activeWeight w on3 + tierS d' counts b j = balWeight d' counts b := by
        have hstep3 : activeWeight w on3 + w lI = activeWeight w on2 := by
          unfold activeWeight
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lI),
              ← Finset.add_sum_erase _ (fun q => if on2 q then w q else 0) (Finset.mem_univ lI)]
          have hcongr : ∑ q ∈ Finset.univ.erase lI, (if on3 q then w q else 0) =
              ∑ q ∈ Finset.univ.erase lI, (if on2 q then w q else 0) :=
            Finset.sum_congr rfl fun q hq => by simp [on3, Function.update_of_ne (Finset.ne_of_mem_erase hq)]
          rw [hcongr]; simp [on3, hlI_on2]; ring
        rw [hw_lI, hW2, tierW_succ] at hstep3
        omega
      have h2p0 : on2 (perm0Idx d' counts b) = true := (validFlips_end_perm hv2).1
      have h2p1 : on2 (perm1Idx d' counts b) = true := (validFlips_end_perm hv2).2
      have hlI_np0 : lI ≠ perm0Idx d' counts b := by intro h; simp [lI, leftIdx, perm0Idx, Fin.ext_iff] at h
      have hlI_np1 : lI ≠ perm1Idx d' counts b := by intro h; simp [lI, leftIdx, perm1Idx, Fin.ext_iff] at h; omega
      have hv3 : ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) on2 [(lI, false)] := by
        refine ⟨h2p0, h2p1, hlI_np0, hlI_np1, by simp [hlI_on2], (fun h => by cases h), ?_,
          ⟨by simp [Function.update_of_ne hlI_np0.symm, h2p0],
           by simp [Function.update_of_ne hlI_np1.symm, h2p1]⟩⟩
        intro _
        rw [hval_lI, hW2]; unfold tierValNat; rw [tierW_zero]
        have := (tierW_strictMono d' counts b).monotone (Nat.zero_le j)
        omega
      -- Step 4: activate step4List j from on3.
      let s4 := step4List d' counts b j hj_le
      have h4_off : ∀ x ∈ s4, on3 x = false := by
        intro x hx
        unfold s4 step4List at hx; rw [List.mem_append] at hx
        have hne_lI : x ≠ lI := by
          intro heq; subst heq
          rcases hx with h | h
          · rw [mem_botList_iff] at h; simp [lI, leftIdx] at h; omega
          · rw [mem_lowerLeftList_iff] at h; simp [lI, leftIdx, p] at h
        dsimp only [on3]; rw [Function.update_of_ne hne_lI]
        change runFlips on1 (deactivateList s2) x = false
        rw [runFlips_deactivateList]
        rcases hx with h | h
        · have hx_s2 : x ∈ s2 := List.mem_append_left _ h
          simp [hx_s2]
        · have hx_not_s2 : x ∉ s2 := by
            unfold s2 step2List; rw [List.mem_append]; push Not
            rw [mem_lowerLeftList_iff] at h
            refine ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerRightList_iff]; unfold lowCount; omega⟩
          simp only [hx_not_s2, ↓reduceIte]
          have hne_rI : x ≠ rI := by
            intro heq; subst heq
            rw [mem_lowerLeftList_iff] at h; simp [rI, rightIdx, lowCount] at h; omega
          dsimp only [on1]; rw [Function.update_of_ne hne_rI]
          rw [mem_lowerLeftList_iff] at h
          have hlt_low : x.val < lowCount d' counts b := by
            unfold lowCount; have := cPref_mono d' counts hj_le; unfold totalPairs; omega
          simp only [onS, balMask, show ¬ x.val < b + 2 by omega, show ¬ x.val = b + 2 by omega,
            hlt_low, ↓reduceIte, Bool.not_eq_false']
          exact hsCur_lo (x.val - (b + 3)) (by omega)
      have h4_bd : ∀ x ∈ s4, activeWeight w on3 + (s4.map w).sum < val x := by
        intro x hx
        rw [sum_weights_step4List d' counts b j hj_le, hW3]
        unfold s4 step4List at hx; rw [List.mem_append] at hx
        have hlt_low : x.val < lowCount d' counts b := by
          rcases hx with h | h
          · rw [mem_botList_iff] at h; unfold lowCount; omega
          · rw [mem_lowerLeftList_iff] at h; unfold lowCount totalPairs
            have := cPref_mono d' counts hj_le; omega
        unfold val buyerValNat; simp only [hlt_low, ↓reduceIte]
        unfold tierValNat; rw [tierW_zero]; omega
      have h3p0 : on3 (perm0Idx d' counts b) = true := hv3.2.2.2.2.2.2.2.1
      have h3p1 : on3 (perm1Idx d' counts b) = true := hv3.2.2.2.2.2.2.2.2
      have h4_np0 : ∀ x ∈ s4, x ≠ perm0Idx d' counts b := fun x hx heq => by
        subst heq; unfold s4 step4List at hx; rw [List.mem_append] at hx
        rcases hx with h | h
        · rw [mem_botList_iff] at h; simp [perm0Idx] at h
        · rw [mem_lowerLeftList_iff] at h; simp [perm0Idx] at h
      have h4_np1 : ∀ x ∈ s4, x ≠ perm1Idx d' counts b := fun x hx heq => by
        subst heq; unfold s4 step4List at hx; rw [List.mem_append] at hx
        rcases hx with h | h
        · rw [mem_botList_iff] at h; simp [perm1Idx] at h
        · rw [mem_lowerLeftList_iff] at h; simp [perm1Idx] at h
      obtain ⟨hv4, hcr4, hmask4⟩ := validFlips_activateList s4 (nodup_step4List d' counts b j hj_le)
        on3 h3p0 h3p1 h4_np0 h4_np1 h4_off h4_bd
      -- Check end mask after Step 4 is `balMask sMid` where `sMid` sets `< cPref j` to `false` and `p` to `true`!
      let sMid : ℕ → Bool := fun q => if q < cPref d' counts j then false else Function.update sCur p true q
      have hend4 : runFlips on3 (activateList s4) = balMask d' counts b sMid := by
        funext x
        rw [runFlips_activateList]
        by_cases hx_lt : x.val < b + 2
        · by_cases hx2 : 2 ≤ x.val
          · have hx4 : x ∈ s4 := List.mem_append_left _ ((mem_botList_iff ..).mpr ⟨hx2, hx_lt⟩)
            simp [hx4, balMask, hx_lt]
          · have hx4 : x ∉ s4 := by
              unfold s4 step4List; rw [List.mem_append]; push Not
              exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerLeftList_iff]; omega⟩
            simp only [hx4, ↓reduceIte]
            have hxp : x = perm0Idx d' counts b ∨ x = perm1Idx d' counts b := by
              rcases (show x.val = 0 ∨ x.val = 1 by omega) with h | h
              · left; exact Fin.ext h
              · right; exact Fin.ext h
            rcases hxp with rfl | rfl
            · rw [h3p0]; simp [balMask, perm0Idx, show 0 < b + 2 by omega]
            · rw [h3p1]; simp [balMask, perm1Idx, show 1 < b + 2 by omega]
        · by_cases hx_ex : x.val = b + 2
          · have hx4 : x ∉ s4 := by
              unfold s4 step4List; rw [List.mem_append]; push Not
              exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerLeftList_iff]; omega⟩
            have hx2 : x ∉ s2 := by
              unfold s2 step2List; rw [List.mem_append]; push Not
              exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerRightList_iff]; unfold lowCount; omega⟩
            simp only [hx4, ↓reduceIte]
            have hne_lI : x ≠ lI := by intro h; subst h; simp [lI, leftIdx] at hx_ex; omega
            have hne_rI : x ≠ rI := by intro h; subst h; simp [rI, rightIdx, lowCount] at hx_ex; omega
            change Function.update (runFlips on1 (deactivateList s2)) lI false x = _
            rw [Function.update_of_ne hne_lI, runFlips_deactivateList]; simp only [hx2, ↓reduceIte]
            dsimp only [on1]; rw [Function.update_of_ne hne_rI]
            simp [onS, balMask, hx_ex]
          · by_cases hx_low : x.val < lowCount d' counts b
            · let q := x.val - (b + 3)
              have hxq : x.val = b + 3 + q := by omega
              by_cases hq_lt : q < cPref d' counts j
              · have hx4 : x ∈ s4 := List.mem_append_right _ ((mem_lowerLeftList_iff ..).mpr ⟨by omega, by omega⟩)
                simp [hx4, balMask, hx_lt, hx_ex, hx_low, sMid, q, hq_lt]
              · have hx4 : x ∉ s4 := by
                  unfold s4 step4List; rw [List.mem_append]; push Not
                  exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerLeftList_iff]; omega⟩
                simp only [hx4, ↓reduceIte]
                by_cases hqp : q = p
                · have hxl : x = lI := Fin.ext (by simp [lI, leftIdx]; omega)
                  have hsub_l : lI.val - (b + 3) = p := by simp [lI, leftIdx]
                  have hnot_lt_p : ¬ p < cPref d' counts j := by unfold p; omega
                  subst hxl
                  simp [on3, balMask, hx_lt, hx_ex, hx_low, hsub_l, sMid, hnot_lt_p]
                · have hne_lI : x ≠ lI := by intro h; apply hqp; simp [lI, leftIdx, Fin.ext_iff] at h; omega
                  have hne_rI : x ≠ rI := by intro h; simp [rI, rightIdx, Fin.ext_iff] at h; omega
                  have hx2 : x ∉ s2 := by
                    unfold s2 step2List; rw [List.mem_append]; push Not
                    exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerRightList_iff]; omega⟩
                  change Function.update (runFlips on1 (deactivateList s2)) lI false x = _
                  rw [Function.update_of_ne hne_lI, runFlips_deactivateList]; simp only [hx2, ↓reduceIte]
                  dsimp only [on1]; rw [Function.update_of_ne hne_rI]
                  simp [onS, balMask, hx_lt, hx_ex, hx_low, sMid, q, hq_lt, Function.update_of_ne hqp]
            · let q := x.val - lowCount d' counts b
              have hx4 : x ∉ s4 := by
                unfold s4 step4List; rw [List.mem_append]; push Not
                exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerLeftList_iff]; unfold lowCount at hx_low; omega⟩
              simp only [hx4, ↓reduceIte]
              have hne_lI : x ≠ lI := by intro h; subst h; simp [lI, leftIdx, lowCount] at hx_low; omega
              change Function.update (runFlips on1 (deactivateList s2)) lI false x = _
              rw [Function.update_of_ne hne_lI, runFlips_deactivateList]
              by_cases hq_lt : q < cPref d' counts j
              · have hx2 : x ∈ s2 := List.mem_append_right _ ((mem_lowerRightList_iff ..).mpr ⟨by omega, by omega⟩)
                simp [hx2, balMask, hx_lt, hx_ex, hx_low, sMid, q, hq_lt]
              · have hx2 : x ∉ s2 := by
                  unfold s2 step2List; rw [List.mem_append]; push Not
                  exact ⟨by rw [mem_botList_iff]; unfold lowCount at hx_low; omega,
                         by rw [mem_lowerRightList_iff]; omega⟩
                simp only [hx2, ↓reduceIte]
                by_cases hqp : q = p
                · have hxr : x = rI := Fin.ext (by simp [rI, rightIdx]; omega)
                  have hsub_r : rI.val - lowCount d' counts b = p := by simp [rI, rightIdx]
                  have hnot_lt_p : ¬ p < cPref d' counts j := by unfold p; omega
                  subst hxr
                  simp [on1, balMask, hx_lt, hx_ex, hx_low, hsub_r, sMid, hnot_lt_p]
                · have hne_rI : x ≠ rI := by intro h; apply hqp; simp [rI, rightIdx, Fin.ext_iff] at h; omega
                  dsimp only [on1]; rw [Function.update_of_ne hne_rI]
                  simp [onS, balMask, hx_lt, hx_ex, hx_low, sMid, q, hq_lt, Function.update_of_ne hqp]
      -- Step 5: recursive `recCall` from `balMask sMid`.
      have hsMid_lo : ∀ q < cPref d' counts j, sMid q = false := fun q hq => by simp [sMid, hq]
      obtain ⟨hv5, hend5, hup5, hdn5, hbot5, hrt5, hsep5⟩ := ih hj_le sMid hsMid_lo
      have hend_final : setSideBelow (cPref d' counts j) sMid = Function.update sCur p true := by
        funext q
        by_cases hq : q < cPref d' counts j
        · have hqp : q ≠ p := by unfold p; omega
          simp [setSideBelow, hq, Function.update_of_ne hqp, hsCur_lo q hq]
        · simp [setSideBelow, sMid, hq]
      -- Assemble Steps 1..5!
      have hv12345 : ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) onS (oneIter u hu) := by
        dsimp only [oneIter]
        refine validFlips_append (validFlips_append (validFlips_append (validFlips_append hv1 ?_) ?_) ?_) ?_
        · simpa [runFlips, on1] using hv2
        · simpa [runFlips_append, runFlips, on1, on2] using hv3
        · simpa [runFlips_append, runFlips, on1, on2, on3] using hv4
        · have hr4 : runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)] ++ activateList s4) =
              balMask d' counts b sMid := by
            simp only [runFlips_append, runFlips_cons, runFlips_nil]
            exact hend4
          change ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b)
            (runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)] ++ activateList s4)) recCall
          rw [hr4]; exact hv5
      have hend_all : runFlips onS (oneIter u hu) = balMask d' counts b (Function.update sCur p true) := by
        dsimp only [oneIter]
        simp only [runFlips_append, runFlips_cons, runFlips_nil]
        change runFlips (runFlips on3 (activateList s4)) recCall = _
        rw [hend4, hend5, hend_final]
      have hup_all : ∀ i ≤ d', flipUp w (tierValNat d' counts b i) onS (oneIter u hu) =
          if i ≤ j then sufProd d' counts i j else 0 := by
        intro i hi
        dsimp only [oneIter]
        simp only [flipUp_append]
        have hr1 : runFlips onS [(rI, true)] = on1 := rfl
        have hr2 : runFlips onS ([(rI, true)] ++ deactivateList s2) = on2 := by rw [runFlips_append]; rfl
        have hr3 : runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)]) = on3 := by
          rw [runFlips_append, hr2]; rfl
        have hr4 : runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)] ++ activateList s4) =
            balMask d' counts b sMid := by rw [runFlips_append, hr3]; exact hend4
        rw [hr1, hr2, hr3, hr4, hup5 i hi]
        -- Step 1 crossing at tierValNat i:
        have hu1 : flipUp w (tierValNat d' counts b i) onS [(rI, true)] = if i ≤ j then 1 else 0 := by
          simp only [flipUp, add_zero]
          change (if activeWeight w onS ≤ tierValNat d' counts b i ∧
            tierValNat d' counts b i < activeWeight w on1 then 1 else 0) = _
          rw [hWS, hW1]
          by_cases hij : i ≤ j
          · have hwi : tierW d' counts b i ≤ tierW d' counts b j := (tierW_strictMono d' counts b).monotone hij
            have hws := tierW_succ d' counts b j
            have hSj := tierS_ge_b d' counts b j
            unfold tierValNat
            simp [hij, show balWeight d' counts b ≤ balWeight d' counts b + tierW d' counts b i + 1 by omega,
              show balWeight d' counts b + tierW d' counts b i + 1 < balWeight d' counts b + tierW d' counts b (j + 1) by omega]
          · have hwi : tierW d' counts b (j + 1) ≤ tierW d' counts b i :=
              (tierW_strictMono d' counts b).monotone (by omega)
            unfold tierValNat
            simp [hij, show ¬ (balWeight d' counts b + tierW d' counts b i + 1 < balWeight d' counts b + tierW d' counts b (j + 1)) by omega]
        -- Step 2 crossing = 0:
        have hu2 : flipUp w (tierValNat d' counts b i) on1 (deactivateList s2) = 0 := by
          refine (hcr2 (tierValNat d' counts b i) ?_).1
          rw [sum_weights_step2List d' counts b j hj_le, hW1]
          by_cases hij : i ≤ j
          · left
            have hwi := (tierW_strictMono d' counts b).monotone hij
            have hws := tierW_succ d' counts b j
            unfold tierValNat; omega
          · right
            have hwi := (tierW_strictMono d' counts b).monotone (show j + 1 ≤ i by omega)
            unfold tierValNat; omega
        -- Step 3 upward crossing = 0 (weight decreases):
        have hu3 : flipUp w (tierValNat d' counts b i) on2 [(lI, false)] = 0 := by
          simp only [flipUp, add_zero]
          change (if activeWeight w on2 ≤ tierValNat d' counts b i ∧
            tierValNat d' counts b i < activeWeight w on3 then 1 else 0) = 0
          have hle : activeWeight w on3 ≤ activeWeight w on2 := by
            have := tierS_ge_b d' counts b j
            omega
          have : ¬ (activeWeight w on2 ≤ tierValNat d' counts b i ∧
            tierValNat d' counts b i < activeWeight w on3) := by omega
          simp [this]
        -- Step 4 crossing = 0 (weight ≤ balWeight < tierValNat 0 ≤ tierValNat i):
        have hu4 : flipUp w (tierValNat d' counts b i) on3 (activateList s4) = 0 := by
          refine (hcr4 (tierValNat d' counts b i) ?_).1
          right
          rw [sum_weights_step4List d' counts b j hj_le, hW3]
          unfold tierValNat; omega
        rw [hu1, hu2, hu3, hu4]
        by_cases hij : i ≤ j
        · simp only [hij, ↓reduceIte]
          have hpos := sufProd_pos d' counts i j
          omega
        · simp only [hij, ↓reduceIte, sufProd_of_ge d' counts (show j ≤ i by omega)]
      have hdn_all : ∀ i ≤ d', flipDown w (tierValNat d' counts b i) onS (oneIter u hu) =
          if i ≤ j then sufProd d' counts i j else 0 := by
        intro i hi
        dsimp only [oneIter]
        simp only [flipDown_append]
        have hr1 : runFlips onS [(rI, true)] = on1 := rfl
        have hr2 : runFlips onS ([(rI, true)] ++ deactivateList s2) = on2 := by rw [runFlips_append]; rfl
        have hr3 : runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)]) = on3 := by
          rw [runFlips_append, hr2]; rfl
        have hr4 : runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)] ++ activateList s4) =
            balMask d' counts b sMid := by rw [runFlips_append, hr3]; exact hend4
        rw [hr1, hr2, hr3, hr4, hdn5 i hi]
        have hd1 : flipDown w (tierValNat d' counts b i) onS [(rI, true)] = 0 := by
          simp only [flipDown, add_zero]
          change (if activeWeight w on1 ≤ tierValNat d' counts b i ∧
            tierValNat d' counts b i < activeWeight w onS then 1 else 0) = 0
          rw [hWS, hW1]
          simp [show ¬ (balWeight d' counts b + tierW d' counts b (j + 1) ≤ tierValNat d' counts b i ∧
            tierValNat d' counts b i < balWeight d' counts b) by omega]
        have hd2 : flipDown w (tierValNat d' counts b i) on1 (deactivateList s2) = 0 := by
          refine (hcr2 (tierValNat d' counts b i) ?_).2
          rw [sum_weights_step2List d' counts b j hj_le, hW1]
          by_cases hij : i ≤ j
          · left; have hwi := (tierW_strictMono d' counts b).monotone hij; have hws := tierW_succ d' counts b j
            unfold tierValNat; omega
          · right; have hwi := (tierW_strictMono d' counts b).monotone (show j + 1 ≤ i by omega)
            unfold tierValNat; omega
        have hd3 : flipDown w (tierValNat d' counts b i) on2 [(lI, false)] = if i ≤ j then 1 else 0 := by
          simp only [flipDown, add_zero]
          change (if activeWeight w on3 ≤ tierValNat d' counts b i ∧
            tierValNat d' counts b i < activeWeight w on2 then 1 else 0) = _
          rw [hW2]
          by_cases hij : i ≤ j
          · have hwi := (tierW_strictMono d' counts b).monotone hij
            unfold tierValNat
            simp [hij, show activeWeight w on3 ≤ balWeight d' counts b + tierW d' counts b i + 1 by omega,
              show balWeight d' counts b + tierW d' counts b i + 1 < balWeight d' counts b + tierW d' counts b j + 2 by omega]
          · have hwi := (tierW_strictMono d' counts b).monotone (show j + 1 ≤ i by omega)
            have hws := tierW_succ d' counts b j
            have hSj := tierS_ge_b d' counts b j
            unfold tierValNat
            simp [hij, show ¬ (balWeight d' counts b + tierW d' counts b i + 1 < balWeight d' counts b + tierW d' counts b j + 2) by omega]
        have hd4 : flipDown w (tierValNat d' counts b i) on3 (activateList s4) = 0 := by
          refine (hcr4 (tierValNat d' counts b i) ?_).2
          right; rw [sum_weights_step4List d' counts b j hj_le, hW3]; unfold tierValNat; omega
        rw [hd1, hd2, hd3, hd4]
        by_cases hij : i ≤ j
        · simp only [hij, ↓reduceIte]
          have hpos := sufProd_pos d' counts i j
          omega
        · simp only [hij, ↓reduceIte, sufProd_of_ge d' counts (show j ≤ i by omega)]
      have hbot_all : ∀ v : Fin b, flipDecs (botIdx d' counts b v) (oneIter u hu) = sufProd d' counts 0 j := by
        intro v
        dsimp only [oneIter, recCall]
        simp only [flipDecs_append, flipDecs_deactivateList (step2List d' counts b j hj_le) (nodup_step2List d' counts b j hj_le),
          flipDecs_activateList, hbot5 v]
        have h1d : flipDecs (botIdx d' counts b v) [(rI, true)] = 0 := by simp [flipDecs]
        have h3d : flipDecs (botIdx d' counts b v) [(lI, false)] = 0 := by
          have hne : lI ≠ botIdx d' counts b v := by
            intro h; simp [lI, leftIdx, botIdx, Fin.ext_iff] at h; have := v.isLt; omega
          simp [flipDecs, hne]
        have hv_mem : botIdx d' counts b v ∈ step2List d' counts b j hj_le :=
          List.mem_append_left _ ((mem_botList_iff ..).mpr ⟨by simp [botIdx], by simp [botIdx]; have := v.isLt; omega⟩)
        rw [h1d, h3d]; simp only [hv_mem, ↓reduceIte]
        have hpos := sufProd_pos d' counts 0 j
        omega
      have hrt_all : ∀ (q : ℕ) (hq : q < totalPairs d' counts),
          flipDecs (rightIdx d' counts b q hq) (oneIter u hu) =
            if pairTier d' counts q < j then sufProd d' counts (pairTier d' counts q + 1) j else 0 := by
        intro q hq
        dsimp only [oneIter, recCall]
        simp only [flipDecs_append, flipDecs_deactivateList (step2List d' counts b j hj_le) (nodup_step2List d' counts b j hj_le),
          flipDecs_activateList, hrt5 q hq]
        have h1d : flipDecs (rightIdx d' counts b q hq) [(rI, true)] = 0 := by simp [flipDecs]
        have h3d : flipDecs (rightIdx d' counts b q hq) [(lI, false)] = 0 := by
          have hne : lI ≠ rightIdx d' counts b q hq := by
            intro h; simp [lI, leftIdx, rightIdx, lowCount, Fin.ext_iff] at h; omega
          simp [flipDecs, hne]
        rw [h1d, h3d]
        by_cases hqt : pairTier d' counts q < j
        · have hq_pref : q < cPref d' counts j := by
            have hspec := pairTier_spec d' counts hq
            exact lt_of_lt_of_le hspec.2.2 (cPref_mono d' counts (Nat.succ_le_of_lt hqt))
          have hmem : rightIdx d' counts b q hq ∈ step2List d' counts b j hj_le :=
            List.mem_append_right _ ((mem_lowerRightList_iff ..).mpr ⟨by simp [rightIdx], by simp [rightIdx]; exact hq_pref⟩)
          simp only [hmem, hqt, ↓reduceIte]
          have hpos := sufProd_pos d' counts (pairTier d' counts q + 1) j
          omega
        · have hq_ge : cPref d' counts j ≤ q := by
            have hspec := pairTier_spec d' counts hq
            exact le_trans (cPref_mono d' counts (not_lt.mp hqt)) hspec.2.1
          have hnotmem : rightIdx d' counts b q hq ∉ step2List d' counts b j hj_le := by
            unfold step2List; rw [List.mem_append]; push Not
            refine ⟨by rw [mem_botList_iff]; simp [rightIdx, lowCount]; omega,
                    by rw [mem_lowerRightList_iff]; simp [rightIdx]; omega⟩
          simp only [hnotmem, hqt, ↓reduceIte]
      have hsep_all : FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) onS (oneIter u hu) := by
        dsimp only [oneIter]
        have hsep1 : FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) onS [(rI, true)] := by
          refine ⟨fun i _ => by rw [hWS]; unfold tierValNat; omega, fun i _ => ?_⟩
          change activeWeight w on1 ≠ tierValNat d' counts b i
          rw [hW1]; unfold tierValNat
          by_cases hij : i ≤ j
          · have := (tierW_strictMono d' counts b).monotone hij; have := tierW_succ d' counts b j; have := tierS_ge_b d' counts b j; omega
          · have := (tierW_strictMono d' counts b).monotone (show j + 1 ≤ i by omega); omega
        have hsep2 : FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) on1 (deactivateList s2) := by
          refine hmask2 (fun W => ∀ i ≤ d', W ≠ tierValNat d' counts b i) fun W hWlo hWhi i _ => ?_
          rw [sum_weights_step2List d' counts b j hj_le, hW1] at hWlo
          rw [hW1] at hWhi
          by_cases hij : i ≤ j
          · have := (tierW_strictMono d' counts b).monotone hij; have := tierW_succ d' counts b j; unfold tierValNat; omega
          · have := (tierW_strictMono d' counts b).monotone (show j + 1 ≤ i by omega); unfold tierValNat; omega
        have hsep3 : FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) on2 [(lI, false)] := by
          refine ⟨fun i _ => by rw [hW2]; by_cases hij : i ≤ j <;> [have := (tierW_strictMono d' counts b).monotone hij; have := (tierW_strictMono d' counts b).monotone (show j + 1 ≤ i by omega)] <;> have := tierW_succ d' counts b j <;> have := tierS_ge_b d' counts b j <;> unfold tierValNat <;> omega,
                  fun i _ => by change activeWeight w on3 ≠ tierValNat d' counts b i; unfold tierValNat; omega⟩
        have hsep4 : FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) on3 (activateList s4) := by
          refine hmask4 (fun W => ∀ i ≤ d', W ≠ tierValNat d' counts b i) fun W _ hWhi i _ => ?_
          rw [sum_weights_step4List d' counts b j hj_le, hW3] at hWhi
          unfold tierValNat; omega
        refine flipsAllMasks_append (flipsAllMasks_append (flipsAllMasks_append (flipsAllMasks_append hsep1 ?_) ?_) ?_) ?_
        · exact hsep2
        · have hr2 : runFlips onS ([(rI, true)] ++ deactivateList s2) = on2 := by
            rw [runFlips_append]; rfl
          change FlipsAllMasks _ (runFlips onS ([(rI, true)] ++ deactivateList s2)) [(lI, false)]
          rw [hr2]; exact hsep3
        · have hr3 : runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)]) = on3 := by
            simp only [runFlips_append, runFlips_cons, runFlips_nil]; rfl
          change FlipsAllMasks _ (runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)])) (activateList s4)
          rw [hr3]; exact hsep4
        · have hr4 : runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)] ++ activateList s4) =
              balMask d' counts b sMid := by
            simp only [runFlips_append, runFlips_cons, runFlips_nil]; exact hend4
          change FlipsAllMasks _ (runFlips onS ([(rI, true)] ++ deactivateList s2 ++ [(lI, false)] ++ activateList s4)) recCall
          rw [hr4]; exact hsep5
      exact ⟨hv12345, hend_all, hup_all, hdn_all, hbot_all, hrt_all, hsep_all⟩
    -- 3. Induct over `m ≤ cNat j` iterations of `oneIter`!
    let loopPrefix : (m : ℕ) → (m ≤ cNat d' counts j) → List (Fin (totBuyers d' counts b) × Bool) :=
      fun m hm => (List.finRange m).flatMap fun u => oneIter u.val (lt_of_lt_of_le u.isLt hm)
    have hloop_succ : ∀ (m : ℕ) (hm : m + 1 ≤ cNat d' counts j),
        loopPrefix (m + 1) hm = loopPrefix m (Nat.le_of_succ_le hm) ++ oneIter m hm := by
      intro m hm
      dsimp only [loopPrefix]
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
      simp only [Fin.val_last]
      rfl
    have hloop_eq : ((List.finRange (cNat d' counts j)).flatMap fun u => oneIter u.val u.isLt) =
        loopPrefix (cNat d' counts j) (le_refl _) := rfl
    have hloop_spec : ∀ (m : ℕ) (hm : m ≤ cNat d' counts j),
        let onStart := balMask d' counts b (setSideBelow (cPref d' counts j) side)
        let lp := loopPrefix m hm
        ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) onStart lp ∧
        runFlips onStart lp = balMask d' counts b (setSideBelow (cPref d' counts j + m) side) ∧
        (∀ i ≤ d', flipUp w (tierValNat d' counts b i) onStart lp =
          if i ≤ j then m * sufProd d' counts i j else 0) ∧
        (∀ i ≤ d', flipDown w (tierValNat d' counts b i) onStart lp =
          if i ≤ j then m * sufProd d' counts i j else 0) ∧
        (∀ v : Fin b, flipDecs (botIdx d' counts b v) lp = m * sufProd d' counts 0 j) ∧
        (∀ (q : ℕ) (hq : q < totalPairs d' counts),
          flipDecs (rightIdx d' counts b q hq) lp =
            if pairTier d' counts q < j then m * sufProd d' counts (pairTier d' counts q + 1) j else 0) ∧
        FlipsAllMasks (fun mask => ∀ i ≤ d', activeWeight w mask ≠ tierValNat d' counts b i) onStart lp := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [loopPrefix, List.finRange_zero, List.flatMap_nil, add_zero, zero_mul, ite_self]
        refine ⟨⟨by simp [balMask, perm0Idx], by simp [balMask, perm1Idx]⟩, rfl,
          fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
          fun i _ => by rw [activeWeight_balMask]; unfold tierValNat; omega⟩
      | succ m ihm =>
        intro hm
        obtain ⟨hvl, hendl, hupl, hdnl, hbotl, hrtl, hsepl⟩ := ihm (Nat.le_of_succ_le hm)
        let sCur := setSideBelow (cPref d' counts j + m) side
        have hsCur_lo : ∀ p' < cPref d' counts j, sCur p' = true := fun p' hp' => by
          simp [sCur, setSideBelow, show p' < cPref d' counts j + m by omega]
        have hsCur_p : sCur (cPref d' counts j + m) = false := by
          simp only [sCur, setSideBelow, lt_irrefl, ↓reduceIte]
          exact hside (cPref d' counts j + m) (by rw [cPref]; omega)
        obtain ⟨hv_it, hend_it, hup_it, hdn_it, hbot_it, hrt_it, hsep_it⟩ :=
          hone m hm sCur hsCur_lo hsCur_p
        have hupd_eq : Function.update sCur (cPref d' counts j + m) true =
            setSideBelow (cPref d' counts j + (m + 1)) side := by
          funext q
          by_cases hq : q = cPref d' counts j + m
          · subst hq; simp [setSideBelow]
          · rw [Function.update_of_ne hq]
            simp only [sCur, setSideBelow]
            have : (q < cPref d' counts j + m) ↔ (q < cPref d' counts j + (m + 1)) := by omega
            simp [this]
        dsimp only
        rw [hloop_succ m hm]
        refine ⟨validFlips_append hvl (by rw [hendl]; exact hv_it),
          by rw [runFlips_append, hendl, hend_it, hupd_eq],
          fun i hi => by
            rw [flipUp_append, hendl, hupl i hi, hup_it i hi]
            split_ifs <;> ring,
          fun i hi => by
            rw [flipDown_append, hendl, hdnl i hi, hdn_it i hi]
            split_ifs <;> ring,
          fun v => by
            rw [flipDecs_append, hbotl v, hbot_it v]; ring,
          fun q hq => by
            rw [flipDecs_append, hrtl q hq, hrt_it q hq]
            split_ifs <;> ring,
          flipsAllMasks_append hsepl (by rw [hendl]; exact hsep_it)⟩
    obtain ⟨hvl, hendl, hupl, hdnl, hbotl, hrtl, hsepl⟩ := hloop_spec (cNat d' counts j) (le_refl _)
    -- Combine `recCall ++ loopPrefix (cNat j)`.
    dsimp only [orderSteps]
    rw [hloop_eq]
    refine ⟨validFlips_append hv0 (by rw [hend0]; exact hvl),
      by rw [runFlips_append, hend0, hendl]; rfl,
      fun i hi => ?_, fun i hi => ?_, fun u => ?_, fun p hp => ?_,
      flipsAllMasks_append hsep0 (by rw [hend0]; exact hsepl)⟩
    · rw [flipUp_append, hend0, hup0 i hi, hupl i hi]
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte, sufProd_succ_right d' counts hij]
        have hpos := sufProd_pos d' counts i j
        have h1 : (1 + cNat d' counts j) * sufProd d' counts i j =
            sufProd d' counts i j + cNat d' counts j * sufProd d' counts i j := by ring
        omega
      · simp only [hij, ↓reduceIte, sufProd_of_ge d' counts (show j ≤ i by omega),
          sufProd_of_ge d' counts (show j + 1 ≤ i by omega)]
    · rw [flipDown_append, hend0, hdn0 i hi, hdnl i hi]
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte, sufProd_succ_right d' counts hij]
        have hpos := sufProd_pos d' counts i j
        have h1 : (1 + cNat d' counts j) * sufProd d' counts i j =
            sufProd d' counts i j + cNat d' counts j * sufProd d' counts i j := by ring
        omega
      · simp only [hij, ↓reduceIte, sufProd_of_ge d' counts (show j ≤ i by omega),
          sufProd_of_ge d' counts (show j + 1 ≤ i by omega)]
    · rw [flipDecs_append, hbot0 u, hbotl u, sufProd_succ_right d' counts (Nat.zero_le j)]
      have hpos := sufProd_pos d' counts 0 j
      have h1 : (1 + cNat d' counts j) * sufProd d' counts 0 j =
          sufProd d' counts 0 j + cNat d' counts j * sufProd d' counts 0 j := by ring
      omega
    · rw [flipDecs_append, hrt0 p hp, hrtl p hp]
      by_cases hlt : pairTier d' counts p < j
      · have hlt1 : pairTier d' counts p < j + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt1, ↓reduceIte, sufProd_succ_right d' counts (show pairTier d' counts p + 1 ≤ j by omega)]
        have hpos := sufProd_pos d' counts (pairTier d' counts p + 1) j
        have h1 : (1 + cNat d' counts j) * sufProd d' counts (pairTier d' counts p + 1) j =
            sufProd d' counts (pairTier d' counts p + 1) j +
            cNat d' counts j * sufProd d' counts (pairTier d' counts p + 1) j := by ring
        omega
      · by_cases heq : pairTier d' counts p = j
        · rw [heq]; simp [sufProd_self]
        · simp only [hlt, show ¬ pairTier d' counts p < j + 1 by omega, ↓reduceIte]

/-- Initialization sequence from `initMask` to `balMask (fun _ => false)`. -/
def initSteps : List (Fin (totBuyers d' counts b) × Bool) :=
  deactivateList (step2List d' counts b d' (le_refl d')) ++
  [(extraIdx d' counts b, false)] ++
  activateList (step4List d' counts b d' (le_refl d'))

/-- Complete Section 5 path: initialization followed by `orderSteps d'`. -/
def fullSharpSteps : List (Fin (totBuyers d' counts b) × Bool) :=
  initSteps d' counts b ++ orderSteps d' counts b d' (le_refl d')

lemma activeWeight_initMask :
    activeWeight (buyerWeight d' counts b) (initMask d' counts b) =
    balWeight d' counts b + (tierValNat d' counts b d' + 1) := by
  -- Compare initMask with balMask (fun _ => true): differs ONLY at extraIdx!
  have hupd : initMask d' counts b =
      Function.update (balMask d' counts b (fun _ => true)) (extraIdx d' counts b) true := by
    funext x
    by_cases hx : x = extraIdx d' counts b
    · subst hx; simp [initMask, extraIdx]
    · rw [Function.update_of_ne hx]
      have hne : x.val ≠ b + 2 := fun h => hx (Fin.ext h)
      unfold initMask balMask
      by_cases h1 : x.val < b + 2
      · simp [h1, show x.val < b + 3 by omega]
      · simp [h1, hne, show ¬ x.val < b + 3 by omega]
  have hex_off : balMask d' counts b (fun _ => true) (extraIdx d' counts b) = false := by
    simp [balMask, extraIdx]
  have hex_w : buyerWeight d' counts b (extraIdx d' counts b) = tierValNat d' counts b d' + 1 := by
    simp [buyerWeight, extraIdx]
  rw [hupd]
  have hstep : activeWeight (buyerWeight d' counts b)
      (Function.update (balMask d' counts b (fun _ => true)) (extraIdx d' counts b) true) =
      activeWeight (buyerWeight d' counts b) (balMask d' counts b (fun _ => true)) +
      buyerWeight d' counts b (extraIdx d' counts b) := by
    unfold activeWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (extraIdx d' counts b)),
        ← Finset.add_sum_erase _ (fun j => if balMask d' counts b (fun _ => true) j then buyerWeight d' counts b j else 0)
          (Finset.mem_univ (extraIdx d' counts b))]
    have hcongr : ∑ j ∈ Finset.univ.erase (extraIdx d' counts b),
        (if Function.update (balMask d' counts b (fun _ => true)) (extraIdx d' counts b) true j then buyerWeight d' counts b j else 0) =
        ∑ j ∈ Finset.univ.erase (extraIdx d' counts b),
        (if balMask d' counts b (fun _ => true) j then buyerWeight d' counts b j else 0) :=
      Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr]; simp [hex_off]; ring
  rw [hstep, activeWeight_balMask, hex_w]

/-- Full verification of `initSteps`: valid, reaches `balMask (fun _ => false)`, 0 up-crossings,
    1 down-crossing at every tier `0..d'`, 1 decrease per bottom and right buyer, and strict
    integer separation from every tier value at every visited mask. -/
lemma initSteps_spec (hb : 1 ≤ b) :
    let w := buyerWeight d' counts b
    let val := buyerValNat d' counts b
    let on₀ := initMask d' counts b
    let steps := initSteps d' counts b
    ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) on₀ steps ∧
    runFlips on₀ steps = balMask d' counts b (fun _ => false) ∧
    (∀ i ≤ d', flipUp w (tierValNat d' counts b i) on₀ steps = 0) ∧
    (∀ i ≤ d', flipDown w (tierValNat d' counts b i) on₀ steps = 1) ∧
    (∀ u : Fin b, flipDecs (botIdx d' counts b u) steps = 1) ∧
    (∀ (p : ℕ) (hp : p < totalPairs d' counts), flipDecs (rightIdx d' counts b p hp) steps = 1) ∧
    FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) on₀ steps := by
  let w := buyerWeight d' counts b
  let val := buyerValNat d' counts b
  let on₀ := initMask d' counts b
  let s2 := step2List d' counts b d' (le_refl d')
  let s4 := step4List d' counts b d' (le_refl d')
  have hW0 : activeWeight w on₀ = balWeight d' counts b + (tierValNat d' counts b d' + 1) :=
    activeWeight_initMask d' counts b
  have h2_on : ∀ x ∈ s2, on₀ x = true := by
    intro x hx; unfold s2 step2List at hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · rw [mem_botList_iff] at h; simp [on₀, initMask, show x.val < b + 3 by omega]
    · rw [mem_lowerRightList_iff] at h
      simp [on₀, initMask, show ¬ x.val < b + 3 by unfold lowCount at h; omega,
        show ¬ x.val < lowCount d' counts b by omega]
  have h2_bd : ∀ x ∈ s2, val x + (s2.map w).sum < activeWeight w on₀ := by
    intro x _
    rw [sum_weights_step2List d' counts b d' (le_refl d'), hW0]
    have hval_le : val x ≤ tierValNat d' counts b d' := by
      unfold val buyerValNat
      split_ifs with hlt
      · exact (tierValNat_strictMono d' counts b).monotone (Nat.zero_le d')
      · have hp : x.val - lowCount d' counts b < totalPairs d' counts := by
          have := x.isLt; unfold totBuyers at this; omega
        have hspec := pairTier_spec d' counts hp
        exact (tierValNat_strictMono d' counts b).monotone (Nat.succ_le_of_lt hspec.1)
    unfold balWeight; omega
  have h2_np0 : ∀ x ∈ s2, x ≠ perm0Idx d' counts b := fun x hx heq => by
    subst heq; unfold s2 step2List at hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · rw [mem_botList_iff] at h; simp [perm0Idx] at h
    · rw [mem_lowerRightList_iff] at h; simp [perm0Idx, lowCount] at h
  have h2_np1 : ∀ x ∈ s2, x ≠ perm1Idx d' counts b := fun x hx heq => by
    subst heq; unfold s2 step2List at hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · rw [mem_botList_iff] at h; simp [perm1Idx] at h
    · rw [mem_lowerRightList_iff] at h; simp [perm1Idx, lowCount] at h; omega
  obtain ⟨hv1, hcr1, hmask1⟩ := validFlips_deactivateList s2 (nodup_step2List d' counts b d' (le_refl d'))
    on₀ (by simp [on₀, initMask, perm0Idx]) (by simp [on₀, initMask, perm1Idx])
    h2_np0 h2_np1 h2_on h2_bd
  let on1 := runFlips on₀ (deactivateList s2)
  have hW1 : activeWeight w on1 = 2 + (tierValNat d' counts b d' + 1) := by
    have hsum := sum_weights_nodup w s2 (nodup_step2List d' counts b d' (le_refl d')) on₀ h2_on
    rw [sum_weights_step2List d' counts b d' (le_refl d'), hW0] at hsum
    unfold balWeight at hsum
    change activeWeight w on1 + tierS d' counts b d' = _ at hsum
    omega
  -- Extra deactivation.
  let ex := extraIdx d' counts b
  let on2 := Function.update on1 ex false
  have hex_not_s2 : ex ∉ s2 := by
    unfold s2 step2List; rw [List.mem_append]; push Not
    exact ⟨by rw [mem_botList_iff]; simp [ex, extraIdx],
           by rw [mem_lowerRightList_iff]; simp [ex, extraIdx, lowCount]; omega⟩
  have hex_on1 : on1 ex = true := by
    change runFlips on₀ (deactivateList s2) ex = true
    rw [runFlips_deactivateList]; simp only [hex_not_s2, ↓reduceIte]
    simp [on₀, initMask, ex, extraIdx]
  have hW2 : activeWeight w on2 = 2 := by
    have hstep : activeWeight w on2 + w ex = activeWeight w on1 := by
      unfold activeWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ex),
          ← Finset.add_sum_erase _ (fun j => if on1 j then w j else 0) (Finset.mem_univ ex)]
      have hcongr : ∑ j ∈ Finset.univ.erase ex, (if on2 j then w j else 0) =
          ∑ j ∈ Finset.univ.erase ex, (if on1 j then w j else 0) :=
        Finset.sum_congr rfl fun j hj => by simp [on2, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]; simp [on2, hex_on1]; ring
    have hex_w : w ex = tierValNat d' counts b d' + 1 := by simp [w, buyerWeight, ex, extraIdx]
    rw [hex_w, hW1] at hstep; omega
  have h1p0 : on1 (perm0Idx d' counts b) = true := (validFlips_end_perm hv1).1
  have h1p1 : on1 (perm1Idx d' counts b) = true := (validFlips_end_perm hv1).2
  have hex_np0 : ex ≠ perm0Idx d' counts b := by intro h; simp [ex, extraIdx, perm0Idx, Fin.ext_iff] at h
  have hex_np1 : ex ≠ perm1Idx d' counts b := by intro h; simp [ex, extraIdx, perm1Idx, Fin.ext_iff] at h
  have hex_val : val ex = tierValNat d' counts b 0 := by
    simp [val, buyerValNat, ex, extraIdx, lowCount, show b + 2 < b + 3 + totalPairs d' counts by omega]
  have hv2 : ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) on1 [(ex, false)] := by
    refine ⟨h1p0, h1p1, hex_np0, hex_np1, by simp [hex_on1], (fun h => by cases h), ?_,
      ⟨by simp [Function.update_of_ne hex_np0.symm, h1p0],
       by simp [Function.update_of_ne hex_np1.symm, h1p1]⟩⟩
    intro _
    rw [hex_val, hW1]
    have := (tierValNat_strictMono d' counts b).monotone (Nat.zero_le d')
    omega
  -- Activate s4 from on2.
  have h4_off : ∀ x ∈ s4, on2 x = false := by
    intro x hx; unfold s4 step4List at hx; rw [List.mem_append] at hx
    have hne_ex : x ≠ ex := by
      intro heq; subst heq; rcases hx with h | h
      · rw [mem_botList_iff] at h; simp [ex, extraIdx] at h
      · rw [mem_lowerLeftList_iff] at h; simp [ex, extraIdx] at h
    dsimp only [on2]; rw [Function.update_of_ne hne_ex]
    change runFlips on₀ (deactivateList s2) x = false
    rw [runFlips_deactivateList]
    rcases hx with h | h
    · have hx_s2 : x ∈ s2 := List.mem_append_left _ h
      simp [hx_s2]
    · rw [mem_lowerLeftList_iff] at h
      have hx_not_s2 : x ∉ s2 := by
        unfold s2 step2List; rw [List.mem_append]; push Not
        exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerRightList_iff]; unfold lowCount totalPairs; omega⟩
      simp only [hx_not_s2, ↓reduceIte]
      have hlt_low : x.val < lowCount d' counts b := by unfold lowCount totalPairs; omega
      simp [on₀, initMask, show ¬ x.val < b + 3 by omega, hlt_low]
  have h4_bd : ∀ x ∈ s4, activeWeight w on2 + (s4.map w).sum < val x := by
    intro x hx
    rw [sum_weights_step4List d' counts b d' (le_refl d'), hW2]
    unfold s4 step4List at hx; rw [List.mem_append] at hx
    have hlt_low : x.val < lowCount d' counts b := by
      rcases hx with h | h
      · rw [mem_botList_iff] at h; unfold lowCount; omega
      · rw [mem_lowerLeftList_iff] at h; unfold lowCount totalPairs; omega
    unfold val buyerValNat; simp only [hlt_low, ↓reduceIte]
    unfold tierValNat balWeight; rw [tierW_zero]; omega
  have h4_np0 : ∀ x ∈ s4, x ≠ perm0Idx d' counts b := fun x hx heq => by
    subst heq; unfold s4 step4List at hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · rw [mem_botList_iff] at h; simp [perm0Idx] at h
    · rw [mem_lowerLeftList_iff] at h; simp [perm0Idx] at h
  have h4_np1 : ∀ x ∈ s4, x ≠ perm1Idx d' counts b := fun x hx heq => by
    subst heq; unfold s4 step4List at hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · rw [mem_botList_iff] at h; simp [perm1Idx] at h
    · rw [mem_lowerLeftList_iff] at h; simp [perm1Idx] at h
  obtain ⟨hv3, hcr3, hmask3⟩ := validFlips_activateList s4 (nodup_step4List d' counts b d' (le_refl d'))
    on2 hv2.2.2.2.2.2.2.2.1 hv2.2.2.2.2.2.2.2.2 h4_np0 h4_np1 h4_off h4_bd
  have hend : runFlips on2 (activateList s4) = balMask d' counts b (fun _ => false) := by
    funext x
    rw [runFlips_activateList]
    by_cases h1 : x.val < b + 2
    · by_cases h2 : 2 ≤ x.val
      · have hx4 : x ∈ s4 := List.mem_append_left _ ((mem_botList_iff ..).mpr ⟨h2, h1⟩)
        simp [hx4, balMask, h1]
      · have hx4 : x ∉ s4 := by
          unfold s4 step4List; rw [List.mem_append]; push Not
          exact ⟨by rw [mem_botList_iff]; omega, by rw [mem_lowerLeftList_iff]; omega⟩
        simp only [hx4, ↓reduceIte]
        rcases (show x.val = 0 ∨ x.val = 1 by omega) with h | h
        · have : x = perm0Idx d' counts b := Fin.ext h
          subst this
          change Function.update on1 ex false (perm0Idx d' counts b) = _
          rw [hv2.2.2.2.2.2.2.2.1]; simp [balMask, perm0Idx, show 0 < b + 2 by omega]
        · have : x = perm1Idx d' counts b := Fin.ext h
          subst this
          change Function.update on1 ex false (perm1Idx d' counts b) = _
          rw [hv2.2.2.2.2.2.2.2.2]; simp [balMask, perm1Idx, show 1 < b + 2 by omega]
    · by_cases hex' : x.val = b + 2
      · have : x = ex := Fin.ext hex'
        subst this
        have hx4 : ex ∉ s4 := by
          unfold s4 step4List; rw [List.mem_append]; push Not
          exact ⟨by rw [mem_botList_iff]; simp [ex, extraIdx], by rw [mem_lowerLeftList_iff]; simp [ex, extraIdx]⟩
        simp only [hx4, ↓reduceIte]
        simp [on2, balMask, ex, extraIdx]
      · by_cases hlow : x.val < lowCount d' counts b
        · have hx4 : x ∈ s4 := List.mem_append_right _ ((mem_lowerLeftList_iff ..).mpr ⟨by omega, by unfold lowCount totalPairs at hlow; omega⟩)
          simp [hx4, balMask, h1, hex', hlow]
        · have hx4 : x ∉ s4 := by
            unfold s4 step4List; rw [List.mem_append]; push Not
            exact ⟨by rw [mem_botList_iff]; unfold lowCount at hlow; omega,
                   by rw [mem_lowerLeftList_iff]; unfold lowCount totalPairs at hlow; omega⟩
          have hx2 : x ∈ s2 := List.mem_append_right _ ((mem_lowerRightList_iff ..).mpr ⟨by omega, by have := x.isLt; unfold totBuyers totalPairs at this; omega⟩)
          have hne_ex : x ≠ ex := fun h => hex' (by rw [h]; rfl)
          simp only [hx4, ↓reduceIte]
          change Function.update (runFlips on₀ (deactivateList s2)) ex false x = _
          rw [Function.update_of_ne hne_ex, runFlips_deactivateList]; simp only [hx2, ↓reduceIte]
          simp [balMask, h1, hex', hlow]
  dsimp only [initSteps]
  refine ⟨validFlips_append (validFlips_append hv1 hv2) (by rw [runFlips_append]; exact hv3),
    by rw [runFlips_append, runFlips_append]; exact hend,
    fun i hi => ?_, fun i hi => ?_, fun u => ?_, fun p hp => ?_, ?_⟩
  · simp only [flipUp_append]
    have hu1 : flipUp w (tierValNat d' counts b i) on₀ (deactivateList s2) = 0 := by
      refine (hcr1 (tierValNat d' counts b i) ?_).1
      left
      rw [sum_weights_step2List d' counts b d' (le_refl d'), hW0]
      have := (tierValNat_strictMono d' counts b).monotone hi
      unfold balWeight; omega
    have hu2 : flipUp w (tierValNat d' counts b i) on1 [(ex, false)] = 0 := by
      simp only [flipUp, add_zero]
      change (if activeWeight w on1 ≤ tierValNat d' counts b i ∧
        tierValNat d' counts b i < activeWeight w on2 then 1 else 0) = 0
      rw [hW1, hW2]
      have hnot : ¬ (2 + (tierValNat d' counts b d' + 1) ≤ tierValNat d' counts b i ∧
        tierValNat d' counts b i < 2) := by omega
      simp only [hnot, ↓reduceIte]
    have hu3 : flipUp w (tierValNat d' counts b i) on2 (activateList s4) = 0 := by
      refine (hcr3 (tierValNat d' counts b i) ?_).1
      right
      rw [sum_weights_step4List d' counts b d' (le_refl d'), hW2]
      unfold tierValNat balWeight; omega
    have hr1 : runFlips on₀ (deactivateList s2) = on1 := rfl
    have hr2 : runFlips on₀ (deactivateList s2 ++ [(ex, false)]) = on2 := by rw [runFlips_append]; rfl
    rw [hr1, hr2, hu1, hu2, hu3]
  · simp only [flipDown_append]
    have hd1 : flipDown w (tierValNat d' counts b i) on₀ (deactivateList s2) = 0 := by
      refine (hcr1 (tierValNat d' counts b i) ?_).2
      left
      rw [sum_weights_step2List d' counts b d' (le_refl d'), hW0]
      have := (tierValNat_strictMono d' counts b).monotone hi
      unfold balWeight; omega
    have hd2 : flipDown w (tierValNat d' counts b i) on1 [(ex, false)] = 1 := by
      simp only [flipDown, add_zero]
      change (if activeWeight w on2 ≤ tierValNat d' counts b i ∧
        tierValNat d' counts b i < activeWeight w on1 then 1 else 0) = 1
      rw [hW1, hW2]
      have hhi := (tierValNat_strictMono d' counts b).monotone hi
      have hlo : 2 ≤ tierValNat d' counts b i := by unfold tierValNat balWeight; omega
      simp [hlo, show tierValNat d' counts b i < 2 + (tierValNat d' counts b d' + 1) by omega]
    have hd3 : flipDown w (tierValNat d' counts b i) on2 (activateList s4) = 0 := by
      refine (hcr3 (tierValNat d' counts b i) ?_).2
      right
      rw [sum_weights_step4List d' counts b d' (le_refl d'), hW2]
      unfold tierValNat balWeight; omega
    have hr1 : runFlips on₀ (deactivateList s2) = on1 := rfl
    have hr2 : runFlips on₀ (deactivateList s2 ++ [(ex, false)]) = on2 := by rw [runFlips_append]; rfl
    rw [hr1, hr2, hd1, hd2, hd3]
  · simp only [flipDecs_append, flipDecs_deactivateList (step2List d' counts b d' (le_refl d')) (nodup_step2List d' counts b d' (le_refl d')),
      flipDecs_activateList]
    have hmem : botIdx d' counts b u ∈ step2List d' counts b d' (le_refl d') :=
      List.mem_append_left _ ((mem_botList_iff ..).mpr ⟨by simp [botIdx], by simp [botIdx]; have := u.isLt; omega⟩)
    have hne : extraIdx d' counts b ≠ botIdx d' counts b u := by
      intro h; simp [extraIdx, botIdx, Fin.ext_iff] at h; have := u.isLt; omega
    simp [hmem, flipDecs, hne]
  · simp only [flipDecs_append, flipDecs_deactivateList (step2List d' counts b d' (le_refl d')) (nodup_step2List d' counts b d' (le_refl d')),
      flipDecs_activateList]
    have hmem : rightIdx d' counts b p hp ∈ step2List d' counts b d' (le_refl d') :=
      List.mem_append_right _ ((mem_lowerRightList_iff ..).mpr ⟨by simp [rightIdx], by simp [rightIdx]; exact hp⟩)
    have hne : extraIdx d' counts b ≠ rightIdx d' counts b p hp := by
      intro h; simp [extraIdx, rightIdx, lowCount, Fin.ext_iff] at h; omega
    simp [hmem, flipDecs, hne]
  · refine flipsAllMasks_append (flipsAllMasks_append ?_ ?_) ?_
    · refine hmask1 (fun W => ∀ i ≤ d', W ≠ tierValNat d' counts b i) fun W hWlo _ i hi => ?_
      rw [sum_weights_step2List d' counts b d' (le_refl d'), hW0] at hWlo
      have := (tierValNat_strictMono d' counts b).monotone hi; unfold balWeight at hWlo; omega
    · refine ⟨fun i hi => by rw [hW1]; have := (tierValNat_strictMono d' counts b).monotone hi; omega,
              fun i _ => by change activeWeight w on2 ≠ tierValNat d' counts b i; rw [hW2]; unfold tierValNat balWeight; omega⟩
    · have hr2 : runFlips on₀ (deactivateList s2 ++ [(ex, false)]) = on2 := by rw [runFlips_append]; rfl
      rw [hr2]
      refine hmask3 (fun W => ∀ i ≤ d', W ≠ tierValNat d' counts b i) fun W _ hWhi i _ => ?_
      rw [sum_weights_step4List d' counts b d' (le_refl d'), hW2] at hWhi
      unfold tierValNat balWeight; omega

/-- Combined Section 5 flip-list properties (also reused directly by Section 6 scaling!). -/
lemma fullSharpSteps_spec (hb : 1 ≤ b) :
    let w := buyerWeight d' counts b
    let val := buyerValNat d' counts b
    let on₀ := initMask d' counts b
    let steps := fullSharpSteps d' counts b
    ValidFlips w val (perm0Idx d' counts b) (perm1Idx d' counts b) on₀ steps ∧
    (∀ i ≤ d', flipUp w (tierValNat d' counts b i) on₀ steps + 1 = sufProd d' counts i d') ∧
    (∀ i ≤ d', flipDown w (tierValNat d' counts b i) on₀ steps = sufProd d' counts i d') ∧
    (∀ u : Fin b, flipDecs (botIdx d' counts b u) steps = sufProd d' counts 0 d') ∧
    (∀ (p : ℕ) (hp : p < totalPairs d' counts),
      flipDecs (rightIdx d' counts b p hp) steps = sufProd d' counts (pairTier d' counts p + 1) d') ∧
    FlipsAllMasks (fun m => ∀ i ≤ d', activeWeight w m ≠ tierValNat d' counts b i) on₀ steps := by
  obtain ⟨hv1, hend1, hup1, hdn1, hbot1, hrt1, hsep1⟩ := initSteps_spec d' counts b hb
  obtain ⟨hv2, _, hup2, hdn2, hbot2, hrt2, hsep2⟩ :=
    orderSteps_spec d' counts b hb d' (le_refl d') (fun _ => false) (fun _ _ => rfl)
  dsimp only [fullSharpSteps]
  refine ⟨validFlips_append hv1 (by rw [hend1]; exact hv2),
    fun i hi => by
      rw [flipUp_append, hend1, hup1 i hi, hup2 i hi]
      have := sufProd_pos d' counts i d'; omega,
    fun i hi => by
      rw [flipDown_append, hend1, hdn1 i hi, hdn2 i hi]
      have := sufProd_pos d' counts i d'; omega,
    fun u => by
      rw [flipDecs_append, hbot1 u, hbot2 u]
      have := sufProd_pos d' counts 0 d'; omega,
    fun p hp => by
      rw [flipDecs_append, hrt1 p hp, hrt2 p hp]
      simp only [(pairTier_spec d' counts hp).1, ↓reduceIte]
      have := sufProd_pos d' counts (pairTier d' counts p + 1) d'; omega,
    flipsAllMasks_append hsep1 (by rw [hend1]; exact hsep2)⟩

lemma sharpMarket_value_facts (hcounts : ∀ j : Fin d', 1 ≤ counts j) (_hb : 1 ≤ b) (capTie : Bool) :
    let M := weightMarket (buyerWeight d' counts b) (buyerValNat d' counts b) capTie
    let t : Fin (d' + 1) → ℝ := fun k => (tierValNat d' counts b k.val : ℝ)
    StrictMono t ∧
    valueSet M = Finset.univ.image t ∧
    valueMult M (t 0) = lowCount d' counts b ∧
    (∀ j : Fin d', valueMult M (t j.succ) = counts j) ∧
    (∀ k : Fin (d' + 1), tierProd M (t k) = sufProd d' counts k.val d') := by
  intro M t
  have hst : StrictMono t := fun i j hij => by
    unfold t; exact_mod_cast tierValNat_strictMono d' counts b hij
  have hval_set : valueSet M = Finset.univ.image t := by
    ext x
    simp only [valueSet, M, weightMarket, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      unfold buyerValNat
      split_ifs with hlt
      · exact ⟨0, rfl⟩
      · have hp : i.val - lowCount d' counts b < totalPairs d' counts := by
          have := i.isLt; unfold totBuyers at this; omega
        have hspec := pairTier_spec d' counts hp
        exact ⟨⟨pairTier d' counts (i.val - lowCount d' counts b) + 1, Nat.succ_lt_succ hspec.1⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      refine Fin.cases ?_ ?_ k
      · refine ⟨perm0Idx d' counts b, ?_⟩
        simp [t, buyerValNat, perm0Idx, lowCount]
      · intro j
        have hcj : 1 ≤ counts j := hcounts j
        let p := cPref d' counts j.val
        have hp : p < totalPairs d' counts := by
          have h1 : p < cPref d' counts (j.val + 1) := by
            dsimp only [p]; rw [cPref, cNat]; simp only [j.isLt, ↓reduceDIte, Fin.eta]; omega
          exact lt_of_lt_of_le h1 (cPref_mono d' counts (Nat.succ_le_of_lt j.isLt))
        have hpt : pairTier d' counts p = j.val :=
          ((pairTier_eq_iff d' counts j.isLt).mpr ⟨le_refl _, by rw [cPref, cNat]; simp only [j.isLt, ↓reduceDIte, Fin.eta]; omega⟩).2
        refine ⟨rightIdx d' counts b p hp, ?_⟩
        unfold buyerValNat rightIdx
        simp [t, show ¬ (lowCount d' counts b + p < lowCount d' counts b) by omega, hpt]
  have hm0 : valueMult M (t 0) = lowCount d' counts b := by
    unfold valueMult
    have hfilt : (Finset.univ.filter fun i : Fin (totBuyers d' counts b) => M.value i = t 0) =
        Finset.univ.filter (fun i : Fin (totBuyers d' counts b) => i.val < lowCount d' counts b) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, weightMarket, t]
      constructor
      · intro h
        by_contra hge
        unfold buyerValNat at h
        simp only [hge, ↓reduceIte] at h
        have hnat : tierValNat d' counts b (pairTier d' counts (i.val - lowCount d' counts b) + 1) =
            tierValNat d' counts b 0 := by exact_mod_cast h
        have hlt := tierValNat_strictMono d' counts b
          (show 0 < pairTier d' counts (i.val - lowCount d' counts b) + 1 by omega)
        omega
      · intro hlt
        simp [buyerValNat, hlt]
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun i : Fin (totBuyers d' counts b) => i.val < lowCount d' counts b)).card =
        (Finset.range (lowCount d' counts b)).card := by
      refine Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun i _ j _ hij => Fin.ext hij) (fun m hm => ?_)
      have hmlt : m < lowCount d' counts b := Finset.mem_range.mp hm
      exact ⟨⟨m, by unfold totBuyers; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
    rw [hcard, Finset.card_range]
  have hmj : ∀ j : Fin d', valueMult M (t j.succ) = counts j := by
    intro j
    unfold valueMult
    have hfilt : (Finset.univ.filter fun i : Fin (totBuyers d' counts b) => M.value i = t j.succ) =
        Finset.univ.filter (fun i : Fin (totBuyers d' counts b) =>
          lowCount d' counts b + cPref d' counts j.val ≤ i.val ∧
          i.val < lowCount d' counts b + cPref d' counts (j.val + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, weightMarket, t]
      constructor
      · intro h
        by_cases hlow : i.val < lowCount d' counts b
        · unfold buyerValNat at h; simp only [hlow, ↓reduceIte] at h
          have hnat : tierValNat d' counts b 0 = tierValNat d' counts b (j.val + 1) := by exact_mod_cast h
          have hlt := tierValNat_strictMono d' counts b (show 0 < j.val + 1 by omega)
          omega
        · unfold buyerValNat at h; simp only [hlow, ↓reduceIte] at h
          have hnat : tierValNat d' counts b (pairTier d' counts (i.val - lowCount d' counts b) + 1) =
              tierValNat d' counts b (j.val + 1) := by exact_mod_cast h
          have hpt : pairTier d' counts (i.val - lowCount d' counts b) = j.val := by
            have := (tierValNat_strictMono d' counts b).injective hnat; omega
          have hp : i.val - lowCount d' counts b < totalPairs d' counts := by
            have := i.isLt; unfold totBuyers at this; omega
          have hiff := (pairTier_eq_iff d' counts j.isLt).mp ⟨hp, hpt⟩
          omega
      · intro ⟨h1, h2⟩
        have hnot : ¬ i.val < lowCount d' counts b := by omega
        unfold buyerValNat; simp only [hnot, ↓reduceIte]
        have hpt : pairTier d' counts (i.val - lowCount d' counts b) = j.val :=
          ((pairTier_eq_iff d' counts j.isLt).mpr ⟨by omega, by omega⟩).2
        rw [hpt]; rfl
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun i : Fin (totBuyers d' counts b) =>
        lowCount d' counts b + cPref d' counts j.val ≤ i.val ∧
        i.val < lowCount d' counts b + cPref d' counts (j.val + 1))).card =
        (Finset.range (counts j)).card := by
      refine Finset.card_bij (fun i _ => i.val - (lowCount d' counts b + cPref d' counts j.val))
        (fun i hi => by
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          have hc : cPref d' counts (j.val + 1) = cPref d' counts j.val + counts j := by
            rw [cPref, cNat]; simp only [j.isLt, ↓reduceDIte]
          omega)
        (fun i hi j' hj' hij => by
          rw [Finset.mem_filter] at hi hj'
          exact Fin.ext (by omega))
        (fun u hu => ?_)
      have hult : u < counts j := Finset.mem_range.mp hu
      have hc : cPref d' counts (j.val + 1) = cPref d' counts j.val + counts j := by
        rw [cPref, cNat]; simp only [j.isLt, ↓reduceDIte]
      have hleU : cPref d' counts (j.val + 1) ≤ totalPairs d' counts :=
        cPref_mono d' counts (Nat.succ_le_of_lt j.isLt)
      refine ⟨⟨lowCount d' counts b + cPref d' counts j.val + u, by unfold totBuyers; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
    rw [hcard, Finset.card_range]
  have htierP : ∀ k : Fin (d' + 1), tierProd M (t k) = sufProd d' counts k.val d' := by
    intro k
    unfold tierProd sufProd
    rw [hval_set]
    have hfilt : (Finset.univ.image t).filter (fun v => t k < v) =
        (Finset.Ico k.val d').image fun r => (tierValNat d' counts b (r + 1) : ℝ) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨m, rfl⟩, hkm⟩
        have hlt : k.val < m.val := hst.lt_iff_lt.mp hkm
        refine ⟨m.val - 1, ⟨by omega, by have := m.isLt; omega⟩, ?_⟩
        simp [t, show m.val - 1 + 1 = m.val by omega]
      · rintro ⟨r, ⟨hkr, hrd'⟩, rfl⟩
        refine ⟨⟨⟨r + 1, Nat.succ_lt_succ hrd'⟩, rfl⟩, ?_⟩
        exact hst (show k < ⟨r + 1, Nat.succ_lt_succ hrd'⟩ by change k.val < r + 1; omega)
    rw [hfilt, Finset.prod_image]
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hrd' : r < d' := (Finset.mem_Ico.mp hr).2
      have hmj_r := hmj ⟨r, hrd'⟩
      change 1 + valueMult M (t (⟨r, hrd'⟩ : Fin d').succ) = 1 + cNat d' counts r
      rw [hmj_r, cNat]; simp only [hrd', ↓reduceDIte]
    · intro r₁ _ r₂ _ heq
      dsimp only at heq
      have hnat : tierValNat d' counts b (r₁ + 1) = tierValNat d' counts b (r₂ + 1) := by exact_mod_cast heq
      have := (tierValNat_strictMono d' counts b).injective hnat
      omega
  exact ⟨hst, hval_set, hm0, hmj, htierP⟩

/-- C6: Simultaneous tightness construction: for every `d' ≥ 0` (`d = d' + 1` tiers), positive
    upper-tier counts `counts`, `b ≥ 1`, and either `capTie` mode, a unit-tick integer market
    with lowest-tier count `n₁ = b + 3 + ∑ counts` has a two-bid tie-free path attaining all
    per-tier crossing bounds, both total bounds, and decrease-run equality for every upper-tier buyer and at least `b` lowest-tier buyers simultaneously. -/
theorem simultaneous_sharpness_construction (d' : ℕ) (counts : Fin d' → ℕ)
    (hcounts : ∀ j : Fin d', 1 ≤ counts j) (b : ℕ) (hb : 1 ≤ b) (capTie : Bool) :
    let n₁ : ℕ := b + 3 + ∑ j : Fin d', counts j
    let n : ℕ := n₁ + ∑ j : Fin d', counts j
    ∃ (M : Market n) (t : Fin (d' + 1) → ℝ) (L : ℕ)
      (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n),
      ValidMarket M ∧ IsUnitTickIntMarket M ∧ M.capTie = capTie ∧
      StrictMono t ∧ valueSet M = Finset.univ.image t ∧
      valueMult M (t 0) = n₁ ∧ (∀ j : Fin d', valueMult M (t j.succ) = counts j) ∧
      IsImprovePath M states movers ∧ UsesTwoIntBids states ∧ NoTiesOnPath M states ∧
      (∀ v ∈ valueSet M,
        upCrossings M states v + 1 = tierProd M v ∧ downCrossings M states v = tierProd M v) ∧
      totalDownCrossings M states + 1 = totalProd M ∧
      totalUpCrossings M states + n + 1 = totalProd M ∧
      (∀ i : Fin n, t 0 < M.value i → decRunCount states movers i = tierProd M (M.value i)) ∧
      b ≤ (Finset.univ.filter fun i : Fin n =>
        M.value i = t 0 ∧ decRunCount states movers i = tierProd M (t 0)).card := by
  have hn1_eq : lowCount d' counts b = b + 3 + ∑ j : Fin d', counts j := by
    unfold lowCount; rw [totalPairs_eq_sum]
  have hn_eq : totBuyers d' counts b = lowCount d' counts b + ∑ j : Fin d', counts j := by
    unfold totBuyers; rw [totalPairs_eq_sum]
  dsimp only
  rw [← hn1_eq, ← hn_eq]
  let w := buyerWeight d' counts b
  let val := buyerValNat d' counts b
  let M := weightMarket w val capTie
  let t : Fin (d' + 1) → ℝ := fun k => (tierValNat d' counts b k.val : ℝ)
  have hn_pos : 0 < totBuyers d' counts b := by unfold totBuyers lowCount; omega
  have hM_valid : ValidMarket M := weightMarket_valid hn_pos w (buyerWeight_pos d' counts b) val capTie
  have hM_int : IsUnitTickIntMarket M := weightMarket_isUnitTickInt w val capTie
  obtain ⟨hst, hval_set, hm0, hmj, htierP⟩ := sharpMarket_value_facts d' counts b hcounts hb capTie
  obtain ⟨hv, hup_f, hdn_f, hbot_f, hrt_f, _⟩ := fullSharpSteps_spec d' counts b hb
  have hne_perm : perm0Idx d' counts b ≠ perm1Idx d' counts b := by
    intro h; simp [perm0Idx, perm1Idx, Fin.ext_iff] at h
  obtain ⟨states, movers, hpath, htwo, hnotie, hup_s, hdn_s, hdec_s⟩ :=
    validFlips_to_improvePath hn_pos (buyerWeight_pos d' counts b) val capTie hne_perm
      (initMask d' counts b) (fullSharpSteps d' counts b) hv
  have hper_v : ∀ v ∈ valueSet M,
      upCrossings M states v + 1 = tierProd M v ∧ downCrossings M states v = tierProd M v := by
    intro v hv_mem
    rw [hval_set, Finset.mem_image] at hv_mem
    obtain ⟨k, _, rfl⟩ := hv_mem
    have hk_le : k.val ≤ d' := Nat.le_of_lt_succ k.isLt
    rw [htierP k]
    have h1 := hup_s (tierValNat d' counts b k.val)
    have h2 := hup_f k.val hk_le
    have h3 := hdn_s (tierValNat d' counts b k.val)
    have h4 := hdn_f k.val hk_le
    refine ⟨?_, ?_⟩
    · change upCrossings (weightMarket (buyerWeight d' counts b) val capTie) states (tierValNat d' counts b k.val : ℝ) + 1 = _
      rw [h1]; exact h2
    · change downCrossings (weightMarket (buyerWeight d' counts b) val capTie) states (tierValNat d' counts b k.val : ℝ) = _
      rw [h3]; exact h4
  have hgroup : ∀ f : ℝ → ℕ,
      ∑ i : Fin (totBuyers d' counts b), f (M.value i) = ∑ v ∈ valueSet M, valueMult M v * f v := by
    intro f
    have h1 : ∑ i : Fin (totBuyers d' counts b), f (M.value i) =
        ∑ v ∈ valueSet M, ∑ i ∈ Finset.univ.filter (fun i => M.value i = v), f (M.value i) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp [valueSet]
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc ∑ i ∈ Finset.univ.filter (fun i => M.value i = v), f (M.value i)
        = ∑ _i ∈ Finset.univ.filter (fun i => M.value i = v), f v :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = valueMult M v * f v := by simp [valueMult]
  have htot_dn : totalDownCrossings M states + 1 = totalProd M := by
    unfold totalDownCrossings
    rw [hgroup (downCrossings M states), totalProd_eq_one_add_sum M]
    have hcongr : ∑ v ∈ valueSet M, valueMult M v * downCrossings M states v =
        ∑ v ∈ valueSet M, valueMult M v * tierProd M v :=
      Finset.sum_congr rfl fun v hv => by rw [(hper_v v hv).2]
    rw [hcongr]; ring
  have htot_up : totalUpCrossings M states + totBuyers d' counts b + 1 = totalProd M := by
    unfold totalUpCrossings
    rw [hgroup (upCrossings M states), totalProd_eq_one_add_sum M]
    have hn_sum : ∑ v ∈ valueSet M, valueMult M v = totBuyers d' counts b := sum_valueMult_eq_n M
    have hcongr : ∑ v ∈ valueSet M, valueMult M v * (upCrossings M states v + 1) =
        ∑ v ∈ valueSet M, valueMult M v * tierProd M v :=
      Finset.sum_congr rfl fun v hv => by rw [(hper_v v hv).1]
    have hdist : ∑ v ∈ valueSet M, valueMult M v * (upCrossings M states v + 1) =
        (∑ v ∈ valueSet M, valueMult M v * upCrossings M states v) +
        ∑ v ∈ valueSet M, valueMult M v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    omega
  have hupper_dec : ∀ i : Fin (totBuyers d' counts b), t 0 < M.value i →
      decRunCount states movers i = tierProd M (M.value i) := by
    intro i hi
    have hnot_low : ¬ i.val < lowCount d' counts b := by
      intro hlow
      have : M.value i = t 0 := by simp [M, weightMarket, val, buyerValNat, hlow, t]
      linarith
    let p := i.val - lowCount d' counts b
    have hp : p < totalPairs d' counts := by have := i.isLt; unfold totBuyers at this; omega
    have hi_eq : i = rightIdx d' counts b p hp := Fin.ext (by simp [rightIdx, p]; omega)
    have hspec := pairTier_spec d' counts hp
    have hval_i : M.value i = t ⟨pairTier d' counts p + 1, Nat.succ_lt_succ hspec.1⟩ := by
      simp [M, weightMarket, val, buyerValNat, hnot_low, p, t]
    rw [hdec_s i, hval_i, hi_eq, hrt_f p hp, htierP]
  have hbot_card : b ≤ (Finset.univ.filter fun i : Fin (totBuyers d' counts b) =>
      M.value i = t 0 ∧ decRunCount states movers i = tierProd M (t 0)).card := by
    have hinj : Function.Injective (botIdx d' counts b) := fun u v h =>
      Fin.ext (by simp [botIdx, Fin.ext_iff] at h; omega)
    have hsub : (Finset.univ.image (botIdx d' counts b)) ⊆
        (Finset.univ.filter fun i : Fin (totBuyers d' counts b) =>
          M.value i = t 0 ∧ decRunCount states movers i = tierProd M (t 0)) := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨u, _, rfl⟩ := hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hlt : (botIdx d' counts b u).val < lowCount d' counts b := by
          unfold botIdx lowCount; dsimp only; have := u.isLt; omega
        simp [M, weightMarket, val, buyerValNat, hlt, t]
      · rw [hdec_s, hbot_f u, htierP 0]; rfl
    calc b = (Finset.univ : Finset (Fin b)).card := (Finset.card_fin b).symm
      _ = (Finset.univ.image (botIdx d' counts b)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  exact ⟨M, t, (fullSharpSteps d' counts b).length, states, movers,
    hM_valid, hM_int, rfl, hst, hval_set, hm0, hmj, hpath, htwo, hnotie,
    hper_v, htot_dn, htot_up, hupper_dec, hbot_card⟩

end Construction

end WalrasianAllOrNothing


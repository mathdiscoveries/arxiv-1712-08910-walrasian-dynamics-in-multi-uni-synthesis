module

public import WalrasianAllOrNothing.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace WalrasianAllOrNothing

open Classical

lemma gridPrice_pos {n : ℕ} {M : Market n} (hM : ValidMarket M) {k : ℕ} (hk : 1 ≤ k) :
    0 < gridPrice M k := by
  unfold gridPrice
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  exact mul_pos hk' hM.2.2.1

lemma gridPrice_mono {n : ℕ} {M : Market n} (hM : ValidMarket M) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    gridPrice M k₁ ≤ gridPrice M k₂ := by
  unfold gridPrice
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (le_of_lt hM.2.2.1)

lemma gridPrice_strictMono {n : ℕ} {M : Market n} (hM : ValidMarket M) {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    gridPrice M k₁ < gridPrice M k₂ := by
  unfold gridPrice
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) hM.2.2.1

lemma gridPrice_le_iff {n : ℕ} {M : Market n} (hM : ValidMarket M) {k₁ k₂ : ℕ} :
    gridPrice M k₁ ≤ gridPrice M k₂ ↔ k₁ ≤ k₂ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge h (gridPrice_strictMono hM hlt)
  · exact gridPrice_mono hM

lemma demand_le_supply {n : ℕ} (M : Market n) (i : Fin n) (p : ℝ) :
    demand M i p ≤ M.supply :=
  min_le_left _ _

lemma demand_le_raw {n : ℕ} (M : Market n) (i : Fin n) (p : ℝ) :
    demand M i p ≤ rawDemand (M.budget i) p :=
  min_le_right _ _

lemma rawDemand_antitone {B p q : ℝ} (hB : 0 ≤ B) (hp : 0 < p) (hpq : p ≤ q) :
    rawDemand B q ≤ rawDemand B p := by
  unfold rawDemand
  exact Nat.floor_mono (div_le_div_of_nonneg_left hB hp hpq)

lemma demand_antitone {n : ℕ} {M : Market n} (hM : ValidMarket M) (i : Fin n)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    demand M i q ≤ demand M i p := by
  unfold demand
  exact min_le_min_left M.supply (rawDemand_antitone (le_of_lt (hM.2.2.2.1 i)) hp hpq)

lemma rawDemand_mul_le {B p : ℝ} (hB : 0 ≤ B) (hp : 0 < p) :
    (rawDemand B p : ℝ) * p ≤ B := by
  unfold rawDemand
  have h1 : (Nat.floor (B / p) : ℝ) ≤ B / p := Nat.floor_le (div_nonneg hB (le_of_lt hp))
  exact (le_div_iff₀ hp).mp h1

lemma rawDemand_eq_zero_of_lt {B p : ℝ} (hB : 0 ≤ B) (hBp : B < p) :
    rawDemand B p = 0 := by
  unfold rawDemand
  have hp : 0 < p := lt_of_le_of_lt hB hBp
  exact Nat.floor_eq_zero.mpr ((div_lt_one hp).mpr hBp)

lemma isEnvyFreePrice_iff {n : ℕ} (M : Market n) (s : Fin n → ℝ) (p : ℝ) :
    IsEnvyFreePrice M s p ↔
      (∑ i : Fin n, if p < s i then demand M i p else 0) ≤ M.supply := by
  constructor
  · rintro ⟨x, hgt, _, _, hsum⟩
    refine le_trans ?_ hsum
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact le_of_eq (hgt i h).symm
    · exact Nat.zero_le _
  · intro hsum
    refine ⟨fun i => if p < s i then demand M i p else 0, ?_, ?_, ?_, hsum⟩
    · intro i h; simp [h]
    · intro i h; simp [not_lt.mpr (le_of_lt h)]
    · intro i h; simp [h]

lemma exists_maxGridIndex_mem {n : ℕ} {M : Market n} (hM : ValidMarket M) :
    ∃ k : ℕ, 1 ≤ k ∧ (∑ i : Fin n, demand M i (gridPrice M k)) ≤ M.supply := by
  let k : ℕ := 1 + ∑ i : Fin n, (Nat.floor (M.budget i / M.tick) + 1)
  refine ⟨k, Nat.le_add_right 1 _, ?_⟩
  have hzero : ∀ i : Fin n, demand M i (gridPrice M k) = 0 := by
    intro i
    have hki : Nat.floor (M.budget i / M.tick) + 1 ≤ k := by
      calc Nat.floor (M.budget i / M.tick) + 1
          ≤ ∑ j : Fin n, (Nat.floor (M.budget j / M.tick) + 1) :=
            Finset.single_le_sum (f := fun j : Fin n => Nat.floor (M.budget j / M.tick) + 1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ k := Nat.le_add_left _ _
    have hlt : M.budget i / M.tick < (k : ℝ) := by
      calc M.budget i / M.tick
          < (Nat.floor (M.budget i / M.tick) : ℝ) + 1 := Nat.lt_floor_add_one _
        _ = ((Nat.floor (M.budget i / M.tick) + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (k : ℝ) := by exact_mod_cast hki
    have hBp : M.budget i < gridPrice M k := by
      unfold gridPrice
      exact (div_lt_iff₀ hM.2.2.1).mp hlt
    unfold demand
    rw [rawDemand_eq_zero_of_lt (le_of_lt (hM.2.2.2.1 i)) hBp]
    simp
  simp [hzero]

lemma maxGridIndex_spec {n : ℕ} {M : Market n} (hM : ValidMarket M) :
    1 ≤ maxGridIndex M ∧
    (∑ i : Fin n, demand M i (gridPrice M (maxGridIndex M))) ≤ M.supply :=
  Nat.sInf_mem (exists_maxGridIndex_mem hM)

lemma exists_ef_index {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ IsEnvyFreePrice M s (gridPrice M k) := by
  obtain ⟨hk1, hsum⟩ := maxGridIndex_spec hM
  refine ⟨maxGridIndex M, hk1, (isEnvyFreePrice_iff M s _).mpr ?_⟩
  refine le_trans ?_ hsum
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> simp

lemma minEFIndex_spec {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ) :
    1 ≤ minEFIndex M s ∧ IsEnvyFreePrice M s (aonPrice M s) :=
  Nat.sInf_mem (exists_ef_index hM s)

lemma minEFIndex_le {n : ℕ} (M : Market n) (s : Fin n → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hef : IsEnvyFreePrice M s (gridPrice M k)) :
    minEFIndex M s ≤ k :=
  Nat.sInf_le ⟨hk, hef⟩

lemma minEFIndex_le_maxGridIndex {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ) :
    minEFIndex M s ≤ maxGridIndex M := by
  obtain ⟨hk1, hsum⟩ := maxGridIndex_spec hM
  refine minEFIndex_le M s hk1 ((isEnvyFreePrice_iff M s _).mpr ?_)
  refine le_trans ?_ hsum
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> simp

lemma aonPrice_pos {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ) :
    0 < aonPrice M s :=
  gridPrice_pos hM (minEFIndex_spec hM s).1

lemma tieRequest_eq_demand_of_le_supply {n : ℕ} (M : Market n) (i : Fin n) (p : ℝ)
    (h : tieRequest M i p ≤ M.supply) :
    tieRequest M i p = demand M i p := by
  rcases M with ⟨sup, tick, B, v, cap⟩
  cases cap
  · simp only [tieRequest, demand, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact (min_eq_right h).symm
  · simp only [tieRequest, demand, ↓reduceIte]

/-- Core invariants of the deterministic index-order tie scan `scanTies`. -/
lemma scanTies_invariants {n : ℕ} (M : Market n) (s : Fin n → ℝ) (p : ℝ)
    (hfeas : (∑ i : Fin n, if p < s i then demand M i p else 0) ≤ M.supply) :
    ∀ j : ℕ,
      let st := scanTies M s p j
      st.1 + ∑ i : Fin n, st.2 i = M.supply ∧
      (∀ i : Fin n, p < s i → st.2 i = demand M i p) ∧
      (∀ i : Fin n, s i < p → st.2 i = 0) ∧
      (∀ i : Fin n, s i = p → j ≤ i.val → st.2 i = 0) ∧
      (∀ i : Fin n, st.2 i = 0 ∨ st.2 i = demand M i p) := by
  intro j
  induction j with
  | zero =>
    simp only [scanTies]
    refine ⟨Nat.sub_add_cancel hfeas, ?_, ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h; simp [not_lt.mpr (le_of_lt h)]
    · intro i h _; simp [h]
    · intro i; split_ifs <;> simp
  | succ j ih =>
    rcases ih with ⟨hsum, hgt, hlt, hge, h0d⟩
    dsimp only [scanTies]
    by_cases hj : j < n
    · simp only [dite_eq_left hj]
      set idx : Fin n := ⟨j, hj⟩
      by_cases htie : s idx = p
      · simp only [ite_eq_left htie]
        set req := tieRequest M idx p
        by_cases hfit : req ≤ (scanTies M s p j).1
        · simp only [ite_eq_left hfit]
          have hidx0 : (scanTies M s p j).2 idx = 0 := hge idx htie (le_refl j)
          have hreq_sup : req ≤ M.supply := by
            have : (scanTies M s p j).1 ≤ M.supply := by omega
            exact le_trans hfit this
          have hreq_eq : req = demand M idx p :=
            tieRequest_eq_demand_of_le_supply M idx p hreq_sup
          have hsum_upd :
              ∑ i : Fin n, Function.update (scanTies M s p j).2 idx req i =
              (∑ i : Fin n, (scanTies M s p j).2 i) + req := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
                ← Finset.add_sum_erase _ (scanTies M s p j).2 (Finset.mem_univ idx)]
            have hrest :
                ∑ i ∈ Finset.univ.erase idx, Function.update (scanTies M s p j).2 idx req i =
                ∑ i ∈ Finset.univ.erase idx, (scanTies M s p j).2 i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [Function.update_self, hrest, hidx0, zero_add, add_comm]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hsum_upd]; omega
          · intro i hi
            have hne : i ≠ idx := by intro heq; subst heq; linarith
            rw [Function.update_of_ne hne]
            exact hgt i hi
          · intro i hi
            have hne : i ≠ idx := by intro heq; subst heq; linarith
            rw [Function.update_of_ne hne]
            exact hlt i hi
          · intro i hi hle
            have hne : i ≠ idx := by
              intro heq; subst heq; exact absurd hle (Nat.not_succ_le_self j)
            rw [Function.update_of_ne hne]
            exact hge i hi (Nat.le_of_succ_le hle)
          · intro i
            by_cases hi : i = idx
            · subst hi; rw [Function.update_self]; exact Or.inr hreq_eq
            · rw [Function.update_of_ne hi]; exact h0d i
        · simp only [ite_eq_right hfit]
          refine ⟨hsum, hgt, hlt, ?_, h0d⟩
          intro i hi hle
          exact hge i hi (Nat.le_of_succ_le hle)
      · simp only [ite_eq_right htie]
        refine ⟨hsum, hgt, hlt, ?_, h0d⟩
        intro i hi hle
        exact hge i hi (Nat.le_of_succ_le hle)
    · simp only [dite_eq_right hj]
      refine ⟨hsum, hgt, hlt, ?_, h0d⟩
      intro i hi hle
      exact hge i hi (Nat.le_of_succ_le hle)

lemma aonAlloc_sum_le {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ) :
    (∑ i : Fin n, aonAlloc M s i) ≤ M.supply := by
  have hfeas := (isEnvyFreePrice_iff M s (aonPrice M s)).mp (minEFIndex_spec hM s).2
  have hinv := (scanTies_invariants M s (aonPrice M s) hfeas n).1
  unfold aonAlloc
  omega

lemma aonAlloc_eq_demand_of_gt {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ)
    (i : Fin n) (h : aonPrice M s < s i) :
    aonAlloc M s i = demand M i (aonPrice M s) := by
  have hfeas := (isEnvyFreePrice_iff M s (aonPrice M s)).mp (minEFIndex_spec hM s).2
  exact (scanTies_invariants M s (aonPrice M s) hfeas n).2.1 i h

lemma aonAlloc_eq_zero_of_lt {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ)
    (i : Fin n) (h : s i < aonPrice M s) :
    aonAlloc M s i = 0 := by
  have hfeas := (isEnvyFreePrice_iff M s (aonPrice M s)).mp (minEFIndex_spec hM s).2
  exact (scanTies_invariants M s (aonPrice M s) hfeas n).2.2.1 i h

lemma aonAlloc_zero_or_demand {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ)
    (i : Fin n) :
    aonAlloc M s i = 0 ∨ aonAlloc M s i = demand M i (aonPrice M s) := by
  have hfeas := (isEnvyFreePrice_iff M s (aonPrice M s)).mp (minEFIndex_spec hM s).2
  exact (scanTies_invariants M s (aonPrice M s) hfeas n).2.2.2.2 i

lemma aonAlloc_eq_demand_of_pos {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ)
    (i : Fin n) (hpos : 0 < aonAlloc M s i) :
    aonAlloc M s i = demand M i (aonPrice M s) := by
  rcases aonAlloc_zero_or_demand hM s i with h0 | hd
  · omega
  · exact hd

lemma aonPrice_le_bid_of_pos {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ)
    (i : Fin n) (hpos : 0 < aonAlloc M s i) :
    aonPrice M s ≤ s i := by
  by_contra hlt
  push Not at hlt
  have h0 := aonAlloc_eq_zero_of_lt hM s i hlt
  omega

lemma aonAlloc_affordable {n : ℕ} {M : Market n} (hM : ValidMarket M) (s : Fin n → ℝ) (i : Fin n) :
    (aonAlloc M s i : ℝ) * aonPrice M s ≤ M.budget i := by
  have hp := aonPrice_pos hM s
  have hB := le_of_lt (hM.2.2.2.1 i)
  rcases aonAlloc_zero_or_demand hM s i with h0 | hd
  · rw [h0]; simp [hB]
  · rw [hd]
    calc (demand M i (aonPrice M s) : ℝ) * aonPrice M s
        ≤ (rawDemand (M.budget i) (aonPrice M s) : ℝ) * aonPrice M s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast demand_le_raw M i _) (le_of_lt hp)
      _ ≤ M.budget i := rawDemand_mul_le hB hp

/-- If buyer `i` wins at `s₁`, then `aonPrice M s₁` remains envy-free under any unilateral
    bid change by buyer `i`, so every replacement price is at most `aonPrice M s₁`. -/
lemma minEFIndex_le_of_winner {n : ℕ} {M : Market n} (hM : ValidMarket M)
    {s₁ s₂ : Fin n → ℝ} {i : Fin n} (hother : ∀ j : Fin n, j ≠ i → s₂ j = s₁ j)
    (hwin : 0 < aonAlloc M s₁ i) :
    minEFIndex M s₂ ≤ minEFIndex M s₁ := by
  have hspec := minEFIndex_spec hM s₁
  refine minEFIndex_le M s₂ hspec.1 ((isEnvyFreePrice_iff M s₂ (aonPrice M s₁)).mpr ?_)
  refine le_trans ?_ (aonAlloc_sum_le hM s₁)
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    rw [aonAlloc_eq_demand_of_pos hM s₁ j hwin]
    split_ifs <;> simp
  · rw [hother j hji]
    split_ifs with hgt
    · exact le_of_eq (aonAlloc_eq_demand_of_gt hM s₁ j hgt).symm
    · exact Nat.zero_le _

lemma aonPrice_le_of_winner {n : ℕ} {M : Market n} (hM : ValidMarket M)
    {s₁ s₂ : Fin n → ℝ} {i : Fin n} (hother : ∀ j : Fin n, j ≠ i → s₂ j = s₁ j)
    (hwin : 0 < aonAlloc M s₁ i) :
    aonPrice M s₂ ≤ aonPrice M s₁ :=
  gridPrice_mono hM (minEFIndex_le_of_winner hM hother hwin)

/-- Any two winning bids by buyer `i` against fixed opponents yield the exact same price,
    quantity, and utility. -/
lemma winning_bids_same_outcome {n : ℕ} {M : Market n} (hM : ValidMarket M)
    {s₁ s₂ : Fin n → ℝ} {i : Fin n} (hother : ∀ j : Fin n, j ≠ i → s₂ j = s₁ j)
    (hw₁ : 0 < aonAlloc M s₁ i) (hw₂ : 0 < aonAlloc M s₂ i) :
    aonPrice M s₁ = aonPrice M s₂ ∧
    aonAlloc M s₁ i = aonAlloc M s₂ i ∧
    aonUtility M s₁ i = aonUtility M s₂ i := by
  have h12 := aonPrice_le_of_winner hM hother hw₁
  have h21 := aonPrice_le_of_winner hM (fun j hj => (hother j hj).symm) hw₂
  have hp : aonPrice M s₁ = aonPrice M s₂ := le_antisymm h21 h12
  have ha : aonAlloc M s₁ i = aonAlloc M s₂ i := by
    rw [aonAlloc_eq_demand_of_pos hM s₁ i hw₁, aonAlloc_eq_demand_of_pos hM s₂ i hw₂, hp]
  have hu : aonUtility M s₁ i = aonUtility M s₂ i := by
    unfold aonUtility
    rw [hp, ha]
  exact ⟨hp, ha, hu⟩

/-- Comparison between a losing bid `l = s₁ i` at price `z` and a winning bid `h = s₂ i`
    at price `w` against fixed opponents: `l ≤ z ≤ w ≤ h` and `l < h`. -/
lemma losing_vs_winning_ineq {n : ℕ} {M : Market n} (hM : ValidMarket M)
    {s₁ s₂ : Fin n → ℝ} {i : Fin n} (hother : ∀ j : Fin n, j ≠ i → s₂ j = s₁ j)
    (hlose : aonAlloc M s₁ i = 0) (hwin : 0 < aonAlloc M s₂ i) :
    s₁ i ≤ aonPrice M s₁ ∧ aonPrice M s₁ ≤ aonPrice M s₂ ∧
    aonPrice M s₂ ≤ s₂ i ∧ s₁ i < s₂ i := by
  have hzw : aonPrice M s₁ ≤ aonPrice M s₂ :=
    aonPrice_le_of_winner hM (fun j hj => (hother j hj).symm) hwin
  have hwh : aonPrice M s₂ ≤ s₂ i := aonPrice_le_bid_of_pos hM s₂ i hwin
  have hlz : s₁ i ≤ aonPrice M s₁ := by
    by_contra hlt
    push Not at hlt
    have hd1 : aonAlloc M s₁ i = demand M i (aonPrice M s₁) :=
      aonAlloc_eq_demand_of_gt hM s₁ i hlt
    have hd2 : aonAlloc M s₂ i = demand M i (aonPrice M s₂) :=
      aonAlloc_eq_demand_of_pos hM s₂ i hwin
    have hdm : demand M i (aonPrice M s₂) ≤ demand M i (aonPrice M s₁) :=
      demand_antitone hM i (aonPrice_pos hM s₁) hzw
    omega
  have hlh : s₁ i < s₂ i := by
    have hle : s₁ i ≤ s₂ i := le_trans hlz (le_trans hzw hwh)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hseq : s₁ = s₂ := funext fun j => if hj : j = i then hj ▸ heq else (hother j hj).symm
    rw [hseq] at hlose
    omega
  exact ⟨hlz, hzw, hwh, hlh⟩

/-- C1: Every strict improvement step is a strict best response over all nonnegative real bids
    and is either a profitable entry (`w < v_i`) or a loss-escaping exit (`v_i < w`). -/
theorem strictImprove_is_strictBestResponse {n : ℕ} (M : Market n) (hM : ValidMarket M)
    (s s' : Fin n → ℝ) (i : Fin n) (hstep : IsStrictImproveStep M s s' i) :
    IsStrictBestResponseStep M s s' i ∧
    ((aonAlloc M s i = 0 ∧ 0 < aonAlloc M s' i ∧
        s i ≤ aonPrice M s ∧ aonPrice M s ≤ aonPrice M s' ∧
        aonPrice M s' ≤ s' i ∧ s i < s' i ∧ aonPrice M s' < M.value i) ∨
     (0 < aonAlloc M s i ∧ aonAlloc M s' i = 0 ∧
        s' i ≤ aonPrice M s' ∧ aonPrice M s' ≤ aonPrice M s ∧
        aonPrice M s ≤ s i ∧ s' i < s i ∧ M.value i < aonPrice M s)) := by
  rcases hstep with ⟨hs, hs', hother, hutil⟩
  by_cases ha : aonAlloc M s i = 0
  · have ha' : 0 < aonAlloc M s' i := by
      by_contra h0
      have ha'0 : aonAlloc M s' i = 0 := by omega
      unfold aonUtility at hutil
      rw [ha, ha'0] at hutil
      simp at hutil
    have h0u : aonUtility M s i = 0 := by unfold aonUtility; rw [ha]; simp
    have hposu : 0 < aonUtility M s' i := by linarith
    have hv : aonPrice M s' < M.value i := by
      unfold aonUtility at hposu
      have hx : (0 : ℝ) < (aonAlloc M s' i : ℝ) := by exact_mod_cast ha'
      have hdiff : 0 < M.value i - aonPrice M s' := by nlinarith
      linarith
    obtain ⟨h1, h2, h3, h4⟩ := losing_vs_winning_ineq hM hother ha ha'
    have hbr : IsStrictBestResponseStep M s s' i := by
      refine ⟨⟨hs, hs', hother, hutil⟩, fun b _ => ?_⟩
      set t := Function.update s i b
      have hot : ∀ j : Fin n, j ≠ i → t j = s' j := fun j hj => by
        show Function.update s i b j = s' j
        rw [Function.update_of_ne hj, hother j hj]
      by_cases hat : aonAlloc M t i = 0
      · have : aonUtility M t i = 0 := by unfold aonUtility; rw [hat]; simp
        linarith
      · have hwt : 0 < aonAlloc M t i := Nat.pos_of_ne_zero hat
        have heq := (winning_bids_same_outcome hM hot ha' hwt).2.2
        exact le_of_eq heq.symm
    exact ⟨hbr, Or.inl ⟨ha, ha', h1, h2, h3, h4, hv⟩⟩
  · have hpos : 0 < aonAlloc M s i := Nat.pos_of_ne_zero ha
    have ha' : aonAlloc M s' i = 0 := by
      by_contra hne
      have hpos' : 0 < aonAlloc M s' i := Nat.pos_of_ne_zero hne
      have heq := (winning_bids_same_outcome hM hother hpos hpos').2.2
      linarith
    have h0u' : aonUtility M s' i = 0 := by unfold aonUtility; rw [ha']; simp
    have hnegu : aonUtility M s i < 0 := by linarith
    have hv : M.value i < aonPrice M s := by
      unfold aonUtility at hnegu
      have hx : (0 : ℝ) < (aonAlloc M s i : ℝ) := by exact_mod_cast hpos
      have hdiff : M.value i - aonPrice M s < 0 := by nlinarith
      linarith
    obtain ⟨h1, h2, h3, h4⟩ :=
      losing_vs_winning_ineq hM (fun j hj => (hother j hj).symm) ha' hpos
    have hbr : IsStrictBestResponseStep M s s' i := by
      refine ⟨⟨hs, hs', hother, hutil⟩, fun b _ => ?_⟩
      set t := Function.update s i b
      have hot : ∀ j : Fin n, j ≠ i → t j = s j := fun j hj => Function.update_of_ne hj _ _
      by_cases hat : aonAlloc M t i = 0
      · have : aonUtility M t i = 0 := by unfold aonUtility; rw [hat]; simp
        linarith
      · have hwt : 0 < aonAlloc M t i := Nat.pos_of_ne_zero hat
        have heq := (winning_bids_same_outcome hM hot hpos hwt).2.2
        linarith
    exact ⟨hbr, Or.inr ⟨hpos, ha', h1, h2, h3, h4, hv⟩⟩

end WalrasianAllOrNothing

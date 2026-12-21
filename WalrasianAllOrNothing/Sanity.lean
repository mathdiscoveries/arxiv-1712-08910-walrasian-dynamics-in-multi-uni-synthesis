module

public import WalrasianAllOrNothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace WalrasianAllOrNothing.Sanity

open Classical

/-!
# Definition Tests and Hypothesis-Satisfiability Witnesses (`WalrasianAllOrNothing`)

- Part 1: Affirmative and negative behavioral tests covering all 33 public definitions and
  structures in `Challenge.lean` (including both `capTie = false` literal-request and
  `capTie = true` capped-request modes, tie-breaking priority in `scanTies`, strict-improvement
  and Nash predicates, crossing/run counters, integer-market predicates, and `maxDownwardCrossings`).
- Part 2: 8 canonical hypothesis-satisfiability witnesses covering all 8 conditional compared
  theorems (`C1`–`C8`).
-/

/-! ## Concrete Toy Markets and Helper Lemmas -/

/-- Simple 1-buyer unit-tick integer market (`m = 2`, `δ = 1`, `B₀ = 2`, `v₀ = 5`, `capTie = false`). -/
def toyMarket1 : Market 1 where
  supply := 2
  tick := 1
  budget := fun _ => 2
  value := fun _ => 5
  capTie := false

/-- Invalid 1-buyer market with zero supply (`m = 0`). -/
def badMarketZeroSupply : Market 1 where
  supply := 0
  tick := 1
  budget := fun _ => 2
  value := fun _ => 5
  capTie := false

/-- 2-buyer tie-test market (`m = 1`, `δ = 1`, `B = (2, 2)`, `v = (5, 5)`), parameterized by `capTie`. -/
def tieMarket2 (cap : Bool) : Market 2 where
  supply := 1
  tick := 1
  budget := fun _ => 2
  value := fun _ => 5
  capTie := cap

/-- Zero bid profile on 1 buyer. -/
def bidZero1 : Fin 1 → ℝ := fun _ => 0

/-- Winning bid profile `s₀ = 2` on 1 buyer. -/
def bidTwo1 : Fin 1 → ℝ := fun _ => 2

/-- One-step bid-increase path from `bidZero1` to `bidTwo1`. -/
def path1States : Fin 2 → Fin 1 → ℝ := fun r => if r.val = 0 then bidZero1 else bidTwo1

/-- Mover sequence for the 1-step path. -/
def path1Movers : Fin 1 → Fin 1 := fun _ => 0

lemma toyMarket1_valid : ValidMarket toyMarket1 := by
  refine ⟨by omega, by simp [toyMarket1], by norm_num [toyMarket1], ?_, ?_⟩
  · intro _; norm_num [toyMarket1]
  · intro _; norm_num [toyMarket1]

lemma toyMarket1_minEF_zero : minEFIndex toyMarket1 bidZero1 = 1 := by
  have hspec := minEFIndex_spec toyMarket1_valid bidZero1
  have hef1 : IsEnvyFreePrice toyMarket1 bidZero1 (gridPrice toyMarket1 1) := by
    rw [isEnvyFreePrice_iff]
    have hnot : ¬ gridPrice toyMarket1 1 < bidZero1 0 := by norm_num [toyMarket1, gridPrice, bidZero1]
    simp only [Fin.sum_univ_one, hnot, ↓reduceIte]
    exact Nat.zero_le _
  have hle := minEFIndex_le toyMarket1 bidZero1 le_rfl hef1
  omega

lemma toyMarket1_minEF_two : minEFIndex toyMarket1 bidTwo1 = 1 := by
  have hspec := minEFIndex_spec toyMarket1_valid bidTwo1
  have hef1 : IsEnvyFreePrice toyMarket1 bidTwo1 (gridPrice toyMarket1 1) := by
    rw [isEnvyFreePrice_iff]
    have hgt : gridPrice toyMarket1 1 < bidTwo1 0 := by norm_num [toyMarket1, gridPrice, bidTwo1]
    have hd : demand toyMarket1 0 (gridPrice toyMarket1 1) = 2 := by
      unfold demand rawDemand toyMarket1 gridPrice
      norm_num
    simp only [Fin.sum_univ_one, hgt, ↓reduceIte, hd]
    simp [toyMarket1]
  have hle := minEFIndex_le toyMarket1 bidTwo1 le_rfl hef1
  omega

lemma toyMarket1_price_zero : aonPrice toyMarket1 bidZero1 = 1 := by
  unfold aonPrice; rw [toyMarket1_minEF_zero]; simp [gridPrice, toyMarket1]

lemma toyMarket1_price_two : aonPrice toyMarket1 bidTwo1 = 1 := by
  unfold aonPrice; rw [toyMarket1_minEF_two]; simp [gridPrice, toyMarket1]

lemma toyMarket1_alloc_zero : aonAlloc toyMarket1 bidZero1 0 = 0 := by
  refine aonAlloc_eq_zero_of_lt toyMarket1_valid bidZero1 0 ?_
  rw [toyMarket1_price_zero]; norm_num [bidZero1]

lemma toyMarket1_alloc_two : aonAlloc toyMarket1 bidTwo1 0 = 2 := by
  have hgt : aonPrice toyMarket1 bidTwo1 < bidTwo1 0 := by
    rw [toyMarket1_price_two]; norm_num [bidTwo1]
  rw [aonAlloc_eq_demand_of_gt toyMarket1_valid bidTwo1 0 hgt, toyMarket1_price_two]
  unfold demand rawDemand toyMarket1
  norm_num

lemma toyMarket1_util_zero : aonUtility toyMarket1 bidZero1 0 = 0 := by
  simp [aonUtility, toyMarket1_alloc_zero]

lemma toyMarket1_util_two : aonUtility toyMarket1 bidTwo1 0 = 8 := by
  unfold aonUtility
  rw [toyMarket1_price_two, toyMarket1_alloc_two]
  norm_num [toyMarket1]

lemma toyMarket1_step : IsStrictImproveStep toyMarket1 bidZero1 bidTwo1 0 := by
  refine ⟨fun _ => by norm_num [bidZero1], fun _ => by norm_num [bidTwo1],
    fun j hj => absurd (Subsingleton.elim j 0) hj, ?_⟩
  rw [toyMarket1_util_zero, toyMarket1_util_two]; norm_num

lemma toyMarket1_path : IsImprovePath toyMarket1 path1States path1Movers := by
  refine ⟨fun _ => by norm_num [path1States, bidZero1], fun t => ?_⟩
  have ht : t = 0 := Subsingleton.elim t 0
  subst ht
  simpa [path1States, path1Movers] using toyMarket1_step

/-! ## Part 1: Affirmative and Negative Tests for All 33 Public Definitions -/

theorem market_pos : Market.supply toyMarket1 = 2 ∧ Market.tick toyMarket1 = 1 :=
  ⟨rfl, rfl⟩

theorem market_neg : Market.capTie toyMarket1 ≠ true := by
  decide

theorem validMarket_pos : ValidMarket toyMarket1 :=
  toyMarket1_valid

theorem validMarket_neg : ¬ ValidMarket badMarketZeroSupply := by
  intro h; have := h.2.1; simp [badMarketZeroSupply] at this

theorem nonnegBids_pos : NonnegBids bidZero1 :=
  fun _ => le_refl 0

theorem nonnegBids_neg : ¬ NonnegBids (fun _ : Fin 1 => (-1 : ℝ)) := by
  intro h; have := h 0; linarith

theorem gridPrice_pos : gridPrice toyMarket1 3 = 3 := by
  norm_num [gridPrice, toyMarket1]

theorem gridPrice_neg : gridPrice toyMarket1 3 ≠ 2 := by
  norm_num [gridPrice, toyMarket1]

theorem rawDemand_pos : rawDemand 7 2 = 3 := by
  unfold rawDemand
  rw [Nat.floor_eq_iff (by norm_num)]
  norm_num

theorem rawDemand_neg : rawDemand 7 2 ≠ 4 := by
  rw [rawDemand_pos]; decide

theorem demand_pos : demand (tieMarket2 true) 0 1 = 1 := by
  unfold demand rawDemand tieMarket2
  norm_num

theorem demand_neg : demand (tieMarket2 true) 0 1 ≠ 2 := by
  rw [demand_pos]; decide

theorem tieRequest_pos :
    tieRequest (tieMarket2 true) 0 1 = 1 ∧ tieRequest (tieMarket2 false) 0 1 = 2 := by
  unfold tieRequest demand rawDemand tieMarket2
  constructor <;> norm_num

theorem tieRequest_neg : tieRequest (tieMarket2 false) 0 1 ≠ 1 := by
  rw [tieRequest_pos.2]; decide

theorem isEnvyFreePrice_pos : IsEnvyFreePrice toyMarket1 bidZero1 1 := by
  rw [isEnvyFreePrice_iff]
  have hnot : ¬ (1 : ℝ) < bidZero1 0 := by norm_num [bidZero1]
  simp [hnot, toyMarket1]

theorem isEnvyFreePrice_neg : ¬ IsEnvyFreePrice (tieMarket2 true) (fun _ => 2) 1 := by
  rw [isEnvyFreePrice_iff]
  have hd : ∀ i : Fin 2, demand (tieMarket2 true) i 1 = 1 := fun i => by
    unfold demand rawDemand tieMarket2; norm_num
  have hsum : (∑ i : Fin 2, if (1 : ℝ) < (2 : ℝ) then demand (tieMarket2 true) i 1 else 0) = 2 := by
    simp [hd]
  rw [hsum]
  simp [tieMarket2]

theorem minEFIndex_pos : minEFIndex toyMarket1 bidZero1 = 1 :=
  toyMarket1_minEF_zero

theorem minEFIndex_neg : minEFIndex toyMarket1 bidZero1 ≠ 2 := by
  rw [toyMarket1_minEF_zero]; decide

theorem aonPrice_pos : aonPrice toyMarket1 bidTwo1 = 1 :=
  toyMarket1_price_two

theorem aonPrice_neg : aonPrice toyMarket1 bidTwo1 ≠ 2 := by
  rw [toyMarket1_price_two]; norm_num

theorem maxGridIndex_pos : maxGridIndex toyMarket1 = 1 := by
  have hspec := maxGridIndex_spec toyMarket1_valid
  have h1 : (∑ i : Fin 1, demand toyMarket1 i (gridPrice toyMarket1 1)) ≤ toyMarket1.supply := by
    unfold demand rawDemand toyMarket1 gridPrice; norm_num
  have hle : maxGridIndex toyMarket1 ≤ 1 :=
    Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧ (∑ i : Fin 1, demand toyMarket1 i (gridPrice toyMarket1 k)) ≤ toyMarket1.supply})
      ⟨le_rfl, h1⟩
  omega

theorem maxGridIndex_neg : maxGridIndex toyMarket1 ≠ 2 := by
  rw [maxGridIndex_pos]; decide

theorem scanTies_pos :
    (scanTies (tieMarket2 true) (fun _ => 1) 1 2).2 0 = 1 ∧
    (scanTies (tieMarket2 true) (fun _ => 1) 1 2).2 1 = 0 := by
  have hreq : ∀ i : Fin 2, tieRequest (tieMarket2 true) i 1 = 1 := fun i => by
    unfold tieRequest demand rawDemand tieMarket2; norm_num
  simp only [scanTies, hreq]
  simp [tieMarket2]

theorem scanTies_neg : (scanTies (tieMarket2 false) (fun _ => 1) 1 2).2 0 ≠ 1 := by
  have hreq : ∀ i : Fin 2, tieRequest (tieMarket2 false) i 1 = 2 := fun i => by
    unfold tieRequest rawDemand tieMarket2; norm_num
  simp only [scanTies, hreq]
  simp [tieMarket2]

theorem aonAlloc_pos : aonAlloc toyMarket1 bidTwo1 0 = 2 :=
  toyMarket1_alloc_two

theorem aonAlloc_neg : aonAlloc toyMarket1 bidZero1 0 ≠ 2 := by
  rw [toyMarket1_alloc_zero]; decide

theorem aonUtility_pos : aonUtility toyMarket1 bidTwo1 0 = 8 :=
  toyMarket1_util_two

theorem aonUtility_neg : aonUtility toyMarket1 bidZero1 0 ≠ 8 := by
  rw [toyMarket1_util_zero]; norm_num

theorem isStrictImproveStep_pos : IsStrictImproveStep toyMarket1 bidZero1 bidTwo1 0 :=
  toyMarket1_step

theorem isStrictImproveStep_neg : ¬ IsStrictImproveStep toyMarket1 bidZero1 bidZero1 0 := by
  intro h; linarith [h.2.2.2]

theorem isStrictBestResponseStep_pos : IsStrictBestResponseStep toyMarket1 bidZero1 bidTwo1 0 :=
  (strictImprove_is_strictBestResponse toyMarket1 toyMarket1_valid bidZero1 bidTwo1 0 toyMarket1_step).1

theorem isStrictBestResponseStep_neg : ¬ IsStrictBestResponseStep toyMarket1 bidTwo1 bidZero1 0 := by
  intro h
  have hlt := h.1.2.2.2
  rw [toyMarket1_util_zero, toyMarket1_util_two] at hlt
  linarith

theorem isPureNashEquilibrium_pos : IsPureNashEquilibrium toyMarket1 bidTwo1 := by
  refine ⟨fun _ => by norm_num [bidTwo1], fun i b hb => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hbr := isStrictBestResponseStep_pos.2 b hb
  have hupd : Function.update bidTwo1 0 b = Function.update bidZero1 0 b := by
    funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
  rw [hupd]; exact hbr

theorem isPureNashEquilibrium_neg : ¬ IsPureNashEquilibrium toyMarket1 bidZero1 := by
  intro h
  have hle := h.2 0 2 (by norm_num)
  have hupd : Function.update bidZero1 0 2 = bidTwo1 := by
    funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [bidTwo1]
  rw [hupd, toyMarket1_util_zero, toyMarket1_util_two] at hle
  linarith

theorem isImprovePath_pos : IsImprovePath toyMarket1 path1States path1Movers :=
  toyMarket1_path

theorem isImprovePath_neg :
    ¬ IsImprovePath toyMarket1 (fun _ : Fin 2 => bidZero1) path1Movers := by
  intro h
  exact isStrictImproveStep_neg (h.2 0)

theorem valueSet_pos : valueSet toyMarket1 = {5} := by
  ext x; simp [valueSet, toyMarket1]

theorem valueSet_neg : (0 : ℝ) ∉ valueSet toyMarket1 := by
  rw [valueSet_pos]; norm_num

theorem valueMult_pos : valueMult toyMarket1 5 = 1 := by
  simp [valueMult, toyMarket1]

theorem valueMult_neg : valueMult toyMarket1 0 ≠ 1 := by
  simp [valueMult, toyMarket1]

theorem tierProd_pos : tierProd toyMarket1 0 = 2 := by
  unfold tierProd
  rw [valueSet_pos]
  have hfilt : ({5} : Finset ℝ).filter (fun v => (0 : ℝ) < v) = {5} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; norm_num
  rw [hfilt, Finset.prod_singleton, valueMult_pos]

theorem tierProd_neg : tierProd toyMarket1 5 ≠ 2 := by
  unfold tierProd
  rw [valueSet_pos]
  have hemp : ({5} : Finset ℝ).filter (fun v => (5 : ℝ) < v) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hlt⟩
    linarith
  rw [hemp, Finset.prod_empty]
  decide

theorem totalProd_pos : totalProd toyMarket1 = 2 := by
  unfold totalProd
  rw [valueSet_pos]
  simp [valueMult_pos]

theorem totalProd_neg : totalProd toyMarket1 ≠ 1 := by
  rw [totalProd_pos]; decide

theorem upCrossings_pos : upCrossings toyMarket1 path1States 1 = 0 := by
  unfold upCrossings
  have h0 : aonPrice toyMarket1 (path1States 0) = 1 := toyMarket1_price_zero
  have h1 : aonPrice toyMarket1 (path1States 1) = 1 := toyMarket1_price_two
  have hemp : (Finset.univ.filter fun t : Fin 1 =>
      aonPrice toyMarket1 (path1States t.castSucc) ≤ 1 ∧
      1 < aonPrice toyMarket1 (path1States t.succ)) = ∅ := by
    ext t; have ht : t = 0 := Subsingleton.elim t 0; subst ht
    simp [h0, h1]
  rw [hemp]; rfl

theorem upCrossings_neg : upCrossings toyMarket1 path1States 1 ≠ 1 := by
  rw [upCrossings_pos]; decide

theorem downCrossings_pos : downCrossings toyMarket1 path1States 1 = 0 := by
  unfold downCrossings
  have h0 : aonPrice toyMarket1 (path1States 0) = 1 := toyMarket1_price_zero
  have h1 : aonPrice toyMarket1 (path1States 1) = 1 := toyMarket1_price_two
  have hemp : (Finset.univ.filter fun t : Fin 1 =>
      aonPrice toyMarket1 (path1States t.succ) ≤ 1 ∧
      1 < aonPrice toyMarket1 (path1States t.castSucc)) = ∅ := by
    ext t; have ht : t = 0 := Subsingleton.elim t 0; subst ht
    simp [h0, h1]
  rw [hemp]; rfl

theorem downCrossings_neg : downCrossings toyMarket1 path1States 1 ≠ 1 := by
  rw [downCrossings_pos]; decide

theorem totalDownCrossings_pos : totalDownCrossings toyMarket1 path1States = 0 := by
  unfold totalDownCrossings downCrossings
  have h0 : aonPrice toyMarket1 (path1States 0) = 1 := toyMarket1_price_zero
  have h1 : aonPrice toyMarket1 (path1States 1) = 1 := toyMarket1_price_two
  simp only [Fin.sum_univ_one]
  have hemp : (Finset.univ.filter fun t : Fin 1 =>
      aonPrice toyMarket1 (path1States t.succ) ≤ toyMarket1.value 0 ∧
      toyMarket1.value 0 < aonPrice toyMarket1 (path1States t.castSucc)) = ∅ := by
    ext t; have ht : t = 0 := Subsingleton.elim t 0; subst ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    change ¬ (aonPrice toyMarket1 (path1States 1) ≤ toyMarket1.value 0 ∧
      toyMarket1.value 0 < aonPrice toyMarket1 (path1States 0))
    rw [h0, h1]; norm_num [toyMarket1]
  rw [hemp]; rfl

theorem totalDownCrossings_neg : totalDownCrossings toyMarket1 path1States ≠ 1 := by
  rw [totalDownCrossings_pos]; decide

theorem totalUpCrossings_pos : totalUpCrossings toyMarket1 path1States = 0 := by
  unfold totalUpCrossings upCrossings
  have h0 : aonPrice toyMarket1 (path1States 0) = 1 := toyMarket1_price_zero
  have h1 : aonPrice toyMarket1 (path1States 1) = 1 := toyMarket1_price_two
  simp only [Fin.sum_univ_one]
  have hemp : (Finset.univ.filter fun t : Fin 1 =>
      aonPrice toyMarket1 (path1States t.castSucc) ≤ toyMarket1.value 0 ∧
      toyMarket1.value 0 < aonPrice toyMarket1 (path1States t.succ)) = ∅ := by
    ext t; have ht : t = 0 := Subsingleton.elim t 0; subst ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    change ¬ (aonPrice toyMarket1 (path1States 0) ≤ toyMarket1.value 0 ∧
      toyMarket1.value 0 < aonPrice toyMarket1 (path1States 1))
    rw [h0, h1]; norm_num [toyMarket1]
  rw [hemp]; rfl

theorem totalUpCrossings_neg : totalUpCrossings toyMarket1 path1States ≠ 1 := by
  rw [totalUpCrossings_pos]; decide

theorem incRunCount_pos : incRunCount path1States path1Movers 0 = 1 := by
  unfold incRunCount
  have hall : (Finset.univ.filter fun t : Fin 1 =>
      path1Movers t = 0 ∧
      path1States t.castSucc 0 < path1States t.succ 0 ∧
      ∀ t' : Fin 1, t' < t → path1Movers t' = 0 →
        (∀ t'' : Fin 1, t' < t'' → t'' < t → path1Movers t'' ≠ 0) →
        path1States t'.succ 0 < path1States t'.castSucc 0) = Finset.univ := by
    ext t; have ht : t = 0 := Subsingleton.elim t 0; subst ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨rfl, ?_, fun t' ht' => absurd ht' (not_lt_of_ge (Nat.zero_le _))⟩
    norm_num [path1States, bidZero1, bidTwo1]
  rw [hall, Finset.card_fin]

theorem incRunCount_neg : incRunCount path1States path1Movers 0 ≠ 0 := by
  rw [incRunCount_pos]; decide

theorem decRunCount_pos : decRunCount path1States path1Movers 0 = 0 := by
  unfold decRunCount
  have hemp : (Finset.univ.filter fun t : Fin 1 =>
      path1Movers t = 0 ∧
      path1States t.succ 0 < path1States t.castSucc 0 ∧
      ∀ t' : Fin 1, t' < t → path1Movers t' = 0 →
        (∀ t'' : Fin 1, t' < t'' → t'' < t → path1Movers t'' ≠ 0) →
        path1States t'.castSucc 0 < path1States t'.succ 0) = ∅ := by
    ext t; have ht : t = 0 := Subsingleton.elim t 0; subst ht
    simp [path1States, bidZero1, bidTwo1]
  rw [hemp]; rfl

theorem decRunCount_neg : decRunCount path1States path1Movers 0 ≠ 1 := by
  rw [decRunCount_pos]; decide

theorem isUnitTickIntMarket_pos : IsUnitTickIntMarket toyMarket1 :=
  ⟨rfl, ⟨fun _ => 2, fun _ => by norm_num [toyMarket1]⟩,
    ⟨fun _ => 5, fun _ => by norm_num [toyMarket1]⟩⟩

theorem isUnitTickIntMarket_neg :
    ¬ IsUnitTickIntMarket { toyMarket1 with tick := 2 } := by
  intro h; have := h.1; norm_num at this

theorem usesTwoIntBids_pos : UsesTwoIntBids path1States := by
  refine ⟨0, 2, by omega, fun r i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  by_cases hr : r.val = 0
  · left; simp [path1States, hr, bidZero1]
  · right; simp [path1States, hr, bidTwo1]

theorem usesTwoIntBids_neg :
    ¬ UsesTwoIntBids (fun r : Fin 3 => fun _ : Fin 1 => (r.val : ℝ)) := by
  rintro ⟨lo, hi, _, hall⟩
  have h0 := hall 0 0
  have h1 := hall 1 0
  have h2 := hall 2 0
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

theorem noTiesOnPath_pos : NoTiesOnPath toyMarket1 path1States := by
  intro r i
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  fin_cases r
  · show bidZero1 0 ≠ aonPrice toyMarket1 bidZero1
    rw [toyMarket1_price_zero]; norm_num [bidZero1]
  · show bidTwo1 0 ≠ aonPrice toyMarket1 bidTwo1
    rw [toyMarket1_price_two]; norm_num [bidTwo1]

theorem noTiesOnPath_neg :
    ¬ NoTiesOnPath toyMarket1 (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℝ)) := by
  intro h
  have hne := h 0 0
  have hmin : minEFIndex toyMarket1 (fun _ => 1) = 1 := by
    have hspec := minEFIndex_spec toyMarket1_valid (fun _ => 1)
    have hef1 : IsEnvyFreePrice toyMarket1 (fun _ => 1) (gridPrice toyMarket1 1) := by
      rw [isEnvyFreePrice_iff]; simp [toyMarket1, gridPrice]
    have hle := minEFIndex_le toyMarket1 (fun _ => 1) le_rfl hef1
    omega
  have hp : aonPrice toyMarket1 (fun _ => 1) = 1 := by
    unfold aonPrice; rw [hmin]; simp [gridPrice, toyMarket1]
  exact hne hp.symm

theorem isAttainableDownCount_pos : IsAttainableDownCount 1 1 0 :=
  ⟨toyMarket1, 1, path1States, path1Movers, toyMarket1_valid,
    by rw [valueSet_pos]; simp, toyMarket1_path, totalDownCrossings_pos⟩

theorem isAttainableDownCount_neg : ¬ IsAttainableDownCount 1 1 2 := by
  rintro ⟨M, L, states, movers, hM, hcard, hpath, heq⟩
  have hle := (maxDownwardCrossings_amgm_upper 1 1 le_rfl le_rfl).2.2
  have hbound := (maxDownwardCrossings_amgm_upper 1 1 le_rfl le_rfl).2.1 2
    ⟨M, L, states, movers, hM, hcard, hpath, heq⟩
  have hnat : maxDownwardCrossings 1 1 ≤ 1 := by simpa using hle
  omega

theorem maxDownwardCrossings_pos : maxDownwardCrossings 1 1 ≤ 1 := by
  have hle := (maxDownwardCrossings_amgm_upper 1 1 le_rfl le_rfl).2.2
  simpa using hle

theorem maxDownwardCrossings_neg : maxDownwardCrossings 1 1 ≠ 2 := by
  have := maxDownwardCrossings_pos; omega

/-! ## Part 2: Hypothesis-Satisfiability Witnesses for All 8 Conditional Compared Theorems -/

theorem nonvac_strictImprove_is_strictBestResponse :
    ∃ (n : ℕ) (M : Market n) (_ : ValidMarket M) (s s' : Fin n → ℝ) (i : Fin n)
      (_ : IsStrictImproveStep M s s' i), True :=
  ⟨1, toyMarket1, toyMarket1_valid, bidZero1, bidTwo1, 0, toyMarket1_step, trivial⟩

theorem nonvac_threshold_crossings_le :
    ∃ (n L : ℕ) (M : Market n) (_ : ValidMarket M)
      (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n)
      (_ : IsImprovePath M states movers) (_ : ℝ), True :=
  ⟨1, 1, toyMarket1, toyMarket1_valid, path1States, path1Movers, toyMarket1_path, 5, trivial⟩

theorem nonvac_total_crossings_le :
    ∃ (n L : ℕ) (M : Market n) (_ : ValidMarket M)
      (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n)
      (_ : IsImprovePath M states movers), True :=
  ⟨1, 1, toyMarket1, toyMarket1_valid, path1States, path1Movers, toyMarket1_path, trivial⟩

theorem nonvac_buyer_runs_le :
    ∃ (n L : ℕ) (M : Market n) (_ : ValidMarket M)
      (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n)
      (_ : IsImprovePath M states movers) (_ : Fin n), True :=
  ⟨1, 1, toyMarket1, toyMarket1_valid, path1States, path1Movers, toyMarket1_path, 0, trivial⟩

theorem nonvac_path_length_le_and_nash_termination :
    ∃ (n : ℕ) (M : Market n) (_ : ValidMarket M), True :=
  ⟨1, toyMarket1, toyMarket1_valid, trivial⟩

theorem nonvac_simultaneous_sharpness_construction :
    ∃ (d' : ℕ) (counts : Fin d' → ℕ) (_ : ∀ j : Fin d', 1 ≤ counts j)
      (b : ℕ) (_ : 1 ≤ b) (_ : Bool), True :=
  ⟨1, fun _ => 1, fun _ => le_rfl, 1, le_rfl, false, trivial⟩

theorem nonvac_maxDownwardCrossings_amgm_upper :
    ∃ (n d : ℕ) (_ : 1 ≤ d) (_ : d ≤ n), True :=
  ⟨4, 2, by omega, by omega, trivial⟩

theorem nonvac_maxDownwardCrossings_asymptotic_lower :
    ∃ (n d : ℕ) (_ : 8 ≤ n) (_ : 1 ≤ d) (_ : d ≤ n), True :=
  ⟨16, 2, by omega, by omega, by omega, trivial⟩

end WalrasianAllOrNothing.Sanity

module

public import WalrasianAllOrNothing.Mechanism
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace WalrasianAllOrNothing

open Classical

/-- General disjoint-interval crossing bound: if between any two elements `x < y` of `S`
    there exists an element `u ∈ T` with `x < u < y`, then `S.card ≤ 1 + T.card`. -/
lemma card_le_succ_of_between {L : ℕ} {S T : Finset (Fin L)}
    (hbet : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ u ∈ T, x < u ∧ u < y) :
    S.card ≤ 1 + T.card := by
  suffices ∀ m : ℕ, ∀ (S T : Finset (Fin L)), S.card = m →
      (∀ x ∈ S, ∀ y ∈ S, x < y → ∃ u ∈ T, x < u ∧ u < y) → S.card ≤ 1 + T.card by
    exact this S.card S T rfl hbet
  intro m
  induction m with
  | zero =>
    intro S T hS _
    omega
  | succ m ih =>
    intro S T hS hbet
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ := S.min' hSne
    have hx₀S : x₀ ∈ S := Finset.min'_mem S hSne
    let S' := S.erase x₀
    have hS'card : S'.card = m := by
      rw [Finset.card_erase_of_mem hx₀S, hS]; simp
    by_cases hS'ne : S'.Nonempty
    · let x₁ := S'.min' hS'ne
      have hx₁S' : x₁ ∈ S' := Finset.min'_mem S' hS'ne
      have hx₁S : x₁ ∈ S := Finset.mem_of_mem_erase hx₁S'
      have hx₀_lt_x₁ : x₀ < x₁ :=
        lt_of_le_of_ne (Finset.min'_le S x₁ hx₁S) (Finset.ne_of_mem_erase hx₁S').symm
      obtain ⟨u₀, hu₀T, _, hu₀_lt_x₁⟩ := hbet x₀ hx₀S x₁ hx₁S hx₀_lt_x₁
      let T' := T.filter (fun u => x₁ < u)
      have hT'_sub : T' ⊆ T.erase u₀ := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_erase]
        refine ⟨?_, hu.1⟩
        intro heq; subst heq
        exact lt_asymm hu₀_lt_x₁ hu.2
      have hT'card : T'.card + 1 ≤ T.card := by
        have h1 := Finset.card_le_card hT'_sub
        rw [Finset.card_erase_of_mem hu₀T] at h1
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u₀, hu₀T⟩
        omega
      have hbet' : ∀ y ∈ S', ∀ z ∈ S', y < z → ∃ u ∈ T', y < u ∧ u < z := by
        intro y hy z hz hyz
        obtain ⟨u, huT, hyu, huz⟩ := hbet y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
        have hx₁y : x₁ ≤ y := Finset.min'_le S' y hy
        exact ⟨u, Finset.mem_filter.mpr ⟨huT, lt_of_le_of_lt hx₁y hyu⟩, hyu, huz⟩
      have hih := ih S' T' hS'card hbet'
      omega
    · have hm0 : m = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
        rw [hS'ne] at hS'card
        simpa using hS'card.symm
      omega

/-- Discrete intermediate value step: if `f r₁ ≤ a < f r₂` for `r₁ ≤ r₂`, then some step
    `t` with `r₁.val ≤ t.val < r₂.val` crosses `a` upward (`f t.castSucc ≤ a < f t.succ`). -/
lemma exists_upCrossing_between {L : ℕ} (f : Fin (L + 1) → ℝ) (a : ℝ)
    {r₁ r₂ : Fin (L + 1)} (hle : r₁ ≤ r₂) (h₁ : f r₁ ≤ a) (h₂ : a < f r₂) :
    ∃ t : Fin L, r₁.val ≤ t.val ∧ t.val < r₂.val ∧ f t.castSucc ≤ a ∧ a < f t.succ := by
  suffices ∀ d : ℕ, ∀ (r₁ r₂ : Fin (L + 1)), r₂.val = r₁.val + d →
      f r₁ ≤ a → a < f r₂ →
      ∃ t : Fin L, r₁.val ≤ t.val ∧ t.val < r₂.val ∧ f t.castSucc ≤ a ∧ a < f t.succ by
    exact this (r₂.val - r₁.val) r₁ r₂ (Nat.add_sub_of_le hle).symm h₁ h₂
  intro d
  induction d with
  | zero =>
    intro r₁ r₂ hd h₁ h₂
    have heq : r₁ = r₂ := Fin.ext (by omega)
    subst heq; linarith
  | succ d ih =>
    intro r₁ r₂ hd h₁ h₂
    have hprev_lt : r₁.val + d < L := by
      have := r₂.isLt; omega
    let t : Fin L := ⟨r₁.val + d, hprev_lt⟩
    have ht_succ : t.succ = r₂ := Fin.ext (by simp [t]; omega)
    by_cases hmid : f t.castSucc ≤ a
    · refine ⟨t, ?_, ?_, hmid, ?_⟩
      · simp [t]
      · simp [t]; omega
      · rw [ht_succ]; exact h₂
    · push Not at hmid
      obtain ⟨u, hu1, hu2, hup1, hup2⟩ := ih r₁ t.castSucc (by simp [t]) h₁ hmid
      refine ⟨u, hu1, ?_, hup1, hup2⟩
      simp [t] at hu2; omega

/-- If `states r₂ i < states r₁ i` along a valid improvement path with `r₁ ≤ r₂`, then buyer `i`
    executes a strict bid-decreasing step (exit) at some `t` with `r₁.val ≤ t.val < r₂.val`. -/
lemma exists_bid_drop_between {n L : ℕ} {M : Market n}
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) (i : Fin n)
    {r₁ r₂ : Fin (L + 1)} (hle : r₁ ≤ r₂) (hdrop : states r₂ i < states r₁ i) :
    ∃ t : Fin L, r₁.val ≤ t.val ∧ t.val < r₂.val ∧
      movers t = i ∧ states t.succ i < states t.castSucc i := by
  suffices ∀ d : ℕ, ∀ (r₁ r₂ : Fin (L + 1)), r₂.val = r₁.val + d →
      states r₂ i < states r₁ i →
      ∃ t : Fin L, r₁.val ≤ t.val ∧ t.val < r₂.val ∧
        movers t = i ∧ states t.succ i < states t.castSucc i by
    exact this (r₂.val - r₁.val) r₁ r₂ (Nat.add_sub_of_le hle).symm hdrop
  intro d
  induction d with
  | zero =>
    intro r₁ r₂ hd hdrop
    have heq : r₁ = r₂ := Fin.ext (by omega)
    subst heq; linarith
  | succ d ih =>
    intro r₁ r₂ hd hdrop
    have hprev_lt : r₁.val + d < L := by
      have := r₂.isLt; omega
    let t : Fin L := ⟨r₁.val + d, hprev_lt⟩
    have ht_succ : t.succ = r₂ := Fin.ext (by simp [t]; omega)
    by_cases hlt : states t.succ i < states t.castSucc i
    · have hmov : movers t = i := by
        by_contra hne
        have heq := (hpath.2 t).2.2.1 i (Ne.symm hne)
        linarith
      refine ⟨t, by simp [t], by simp [t]; omega, hmov, hlt⟩
    · push Not at hlt
      rw [ht_succ] at hlt
      have hdrop' : states t.castSucc i < states r₁ i := lt_of_le_of_lt hlt hdrop
      obtain ⟨u, hu1, hu2, hmov, hu_drop⟩ := ih r₁ t.castSucc (by simp [t]) hdrop'
      refine ⟨u, hu1, ?_, hmov, hu_drop⟩
      simp [t] at hu2; omega

/-- Every upward crossing of threshold `a` is an entry by some buyer with `a < M.value (movers t)`. -/
lemma upCrossing_step_is_entry {n L : ℕ} {M : Market n} (hM : ValidMarket M)
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) {a : ℝ} {t : Fin L}
    (hup : aonPrice M (states t.castSucc) ≤ a ∧ a < aonPrice M (states t.succ)) :
    aonAlloc M (states t.castSucc) (movers t) = 0 ∧
    0 < aonAlloc M (states t.succ) (movers t) ∧
    states t.castSucc (movers t) ≤ aonPrice M (states t.castSucc) ∧
    aonPrice M (states t.castSucc) ≤ aonPrice M (states t.succ) ∧
    aonPrice M (states t.succ) ≤ states t.succ (movers t) ∧
    states t.castSucc (movers t) < states t.succ (movers t) ∧
    aonPrice M (states t.succ) < M.value (movers t) := by
  rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t)).2 with hentry | hexit
  · exact hentry
  · linarith [hexit.2.2.2.1]

/-- Between any two upward crossings of `a` caused by buyer `i`, there is a strictly
    intervening upward crossing of `M.value i`. -/
lemma buyer_upCrossings_le {n L : ℕ} {M : Market n} (hM : ValidMarket M)
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) (a : ℝ) (i : Fin n) :
    (Finset.univ.filter fun t : Fin L =>
      movers t = i ∧ aonPrice M (states t.castSucc) ≤ a ∧ a < aonPrice M (states t.succ)).card ≤
    1 + upCrossings M states (M.value i) := by
  unfold upCrossings
  refine card_le_succ_of_between fun t₁ ht₁ t₂ ht₂ h12 => ?_
  rw [Finset.mem_filter] at ht₁ ht₂
  rcases ht₁.2 with ⟨hm1, hp1, hq1⟩
  rcases ht₂.2 with ⟨hm2, hp2, hq2⟩
  have he1 := upCrossing_step_is_entry hM hpath ⟨hp1, hq1⟩
  have he2 := upCrossing_step_is_entry hM hpath ⟨hp2, hq2⟩
  rw [hm1] at he1
  rw [hm2] at he2
  have hle : t₁.succ ≤ t₂.castSucc := by
    change t₁.val + 1 ≤ t₂.val
    exact h12
  have hdrop : states t₂.castSucc i < states t₁.succ i := by
    linarith [he2.2.2.1, hp2, hq1, he1.2.2.2.2.1]
  obtain ⟨td, htd1, htd2, hmd, hdrop_d⟩ := exists_bid_drop_between hpath i hle hdrop
  have hexit_d : M.value i < aonPrice M (states td.castSucc) := by
    rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 td)).2 with hentry | hexit
    · rw [hmd] at hentry; linarith [hentry.2.2.2.2.2.1]
    · rw [hmd] at hexit; exact hexit.2.2.2.2.2.2
  have hle_d : t₁.succ ≤ td.castSucc := by
    change t₁.val + 1 ≤ td.val
    exact htd1
  obtain ⟨u, hu1, hu2, hup1, hup2⟩ :=
    exists_upCrossing_between (fun r => aonPrice M (states r)) (M.value i) hle_d
      (le_of_lt he1.2.2.2.2.2.2) hexit_d
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup1, hup2⟩, ?_, ?_⟩
  · change t₁.val < u.val; simp at hu1; omega
  · change u.val < t₂.val; simp at hu2 htd2; omega

/-- Pure finite-set telescoping identity:
    `1 + ∑ v ∈ S, c v * (∏ w ∈ S.filter (v < ·), (1 + c w)) = ∏ v ∈ S, (1 + c v)`. -/
lemma one_add_sum_mul_suffix_prod (S : Finset ℝ) (c : ℝ → ℕ) :
    1 + ∑ v ∈ S, c v * (∏ w ∈ S.filter (fun w => v < w), (1 + c w)) =
    ∏ v ∈ S, (1 + c v) := by
  suffices ∀ m : ℕ, ∀ S : Finset ℝ, S.card = m →
      1 + ∑ v ∈ S, c v * (∏ w ∈ S.filter (fun w => v < w), (1 + c w)) =
      ∏ v ∈ S, (1 + c v) by
    exact this S.card S rfl
  intro m
  induction m with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero.mp hS]
    simp
  | succ m ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hSne
    have hxS : x ∈ S := Finset.min'_mem S hSne
    let S' := S.erase x
    have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem hxS, hS]; simp
    have hfilt_x : S.filter (fun w => x < w) = S' := by
      ext w
      simp only [Finset.mem_filter, S', Finset.mem_erase]
      constructor
      · intro ⟨hwS, hxw⟩
        exact ⟨ne_of_gt hxw, hwS⟩
      · intro ⟨hne, hwS⟩
        exact ⟨hwS, lt_of_le_of_ne (Finset.min'_le S w hwS) hne.symm⟩
    have hfilt_other : ∀ v ∈ S', S.filter (fun w => v < w) = S'.filter (fun w => v < w) := by
      intro v hv
      have hxv : x < v :=
        lt_of_le_of_ne (Finset.min'_le S v (Finset.mem_of_mem_erase hv))
          (Finset.ne_of_mem_erase hv).symm
      ext w
      simp only [Finset.mem_filter, S', Finset.mem_erase]
      constructor
      · intro ⟨hwS, hvw⟩
        exact ⟨⟨ne_of_gt (lt_trans hxv hvw), hwS⟩, hvw⟩
      · intro ⟨⟨_, hwS⟩, hvw⟩
        exact ⟨hwS, hvw⟩
    rw [← Finset.add_sum_erase _ _ hxS, ← Finset.mul_prod_erase _ _ hxS, hfilt_x]
    have hcongr :
        ∑ v ∈ S', c v * (∏ w ∈ S.filter (fun w => v < w), (1 + c w)) =
        ∑ v ∈ S', c v * (∏ w ∈ S'.filter (fun w => v < w), (1 + c w)) :=
      Finset.sum_congr rfl fun v hv => by rw [hfilt_other v hv]
    rw [hcongr]
    have hih := ih S' hS'card
    calc 1 + (c x * ∏ w ∈ S', (1 + c w) +
              ∑ v ∈ S', c v * ∏ w ∈ S'.filter (fun w => v < w), (1 + c w))
        = c x * ∏ w ∈ S', (1 + c w) +
          (1 + ∑ v ∈ S', c v * ∏ w ∈ S'.filter (fun w => v < w), (1 + c w)) := by ring
      _ = c x * ∏ w ∈ S', (1 + c w) + ∏ w ∈ S', (1 + c w) := by rw [hih]
      _ = (1 + c x) * ∏ w ∈ S', (1 + c w) := by ring

/-- Downward crossings of `a` exceed upward crossings of `a` by at most `1`. -/
lemma downCrossings_le_succ_upCrossings {n L : ℕ} (M : Market n)
    (states : Fin (L + 1) → Fin n → ℝ) (a : ℝ) :
    downCrossings M states a ≤ 1 + upCrossings M states a := by
  unfold downCrossings upCrossings
  refine card_le_succ_of_between fun t₁ ht₁ t₂ ht₂ h12 => ?_
  rw [Finset.mem_filter] at ht₁ ht₂
  have hle : t₁.succ ≤ t₂.castSucc := by
    change t₁.val + 1 ≤ t₂.val
    exact h12
  obtain ⟨u, hu1, hu2, hup1, hup2⟩ :=
    exists_upCrossing_between (fun r => aonPrice M (states r)) a hle ht₁.2.1 ht₂.2.2
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup1, hup2⟩, ?_, ?_⟩
  · change t₁.val < u.val; simp at hu1; omega
  · change u.val < t₂.val; simp at hu2; omega

/-- Upward crossing recurrence: `U(a) ≤ ∑_{i : a < v_i} (1 + U(v_i))`. -/
lemma upCrossings_le_sum_buyers {n L : ℕ} {M : Market n} (hM : ValidMarket M)
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) (a : ℝ) :
    upCrossings M states a ≤
    ∑ v ∈ (valueSet M).filter (fun v => a < v),
      valueMult M v * (1 + upCrossings M states v) := by
  let Uset := Finset.univ.filter fun t : Fin L =>
    aonPrice M (states t.castSucc) ≤ a ∧ a < aonPrice M (states t.succ)
  have hpart : Uset.card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => a < M.value i),
        (Uset.filter (fun t => movers t = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        have hent := upCrossing_step_is_entry hM hpath (Finset.mem_filter.mp ht).2
        have hlt : a < M.value (movers t) :=
          lt_trans (Finset.mem_filter.mp ht).2.2 hent.2.2.2.2.2.2
        exact ⟨movers t, hlt, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t hti htj
      rw [Finset.mem_filter] at hti htj
      exact hij (hti.2.symm.trans htj.2)
  have h1 : upCrossings M states a ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => a < M.value i),
        (1 + upCrossings M states (M.value i)) := by
    change Uset.card ≤ _
    rw [hpart]
    refine Finset.sum_le_sum fun i _ => ?_
    have heq : Uset.filter (fun t => movers t = i) =
        Finset.univ.filter (fun t : Fin L =>
          movers t = i ∧ aonPrice M (states t.castSucc) ≤ a ∧ a < aonPrice M (states t.succ)) := by
      ext t; simp [Uset, and_comm]
    rw [heq]
    exact buyer_upCrossings_le hM hpath a i
  refine le_trans h1 (le_of_eq ?_)
  have hgrp :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => a < M.value i),
        (1 + upCrossings M states (M.value i)) =
      ∑ v ∈ (valueSet M).filter (fun v => a < v),
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => M.value i = v),
          (1 + upCrossings M states (M.value i)) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, valueSet,
        Finset.mem_image]
      constructor
      · intro ha; exact ⟨M.value i, ⟨⟨i, rfl⟩, ha⟩, rfl⟩
      · rintro ⟨v, ⟨_, hav⟩, rfl⟩; exact hav
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hgrp]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => M.value i = v),
        (1 + upCrossings M states (M.value i))
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => M.value i = v),
          (1 + upCrossings M states v) :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = valueMult M v * (1 + upCrossings M states v) := by
        simp [valueMult]

/-- C2: Simultaneous threshold-crossing bounds `U(a) + 1 ≤ P(a)` and `D(a) ≤ P(a)` for every
    real threshold `a`. -/
theorem threshold_crossings_le {n L : ℕ} (M : Market n) (hM : ValidMarket M)
    (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n)
    (hpath : IsImprovePath M states movers) (a : ℝ) :
    upCrossings M states a + 1 ≤ tierProd M a ∧
    downCrossings M states a ≤ tierProd M a := by
  have hup : ∀ a : ℝ, upCrossings M states a + 1 ≤ tierProd M a := by
    suffices ∀ m : ℕ, ∀ a : ℝ,
        ((valueSet M).filter (fun v => a < v)).card ≤ m →
        upCrossings M states a + 1 ≤ tierProd M a by
      intro a; exact this _ a (le_refl _)
    intro m
    induction m with
    | zero =>
      intro a hcard
      have hemp : (valueSet M).filter (fun v => a < v) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hU0 : upCrossings M states a = 0 := by
        have hle := upCrossings_le_sum_buyers hM hpath a
        rw [hemp] at hle
        simpa using hle
      unfold tierProd
      rw [hemp, hU0]
      simp
    | succ m ih =>
      intro a hcard
      set S := (valueSet M).filter (fun v => a < v) with hS_def
      have h1 : upCrossings M states a ≤ ∑ v ∈ S, valueMult M v * (1 + upCrossings M states v) :=
        upCrossings_le_sum_buyers hM hpath a
      have h2 : ∑ v ∈ S, valueMult M v * (1 + upCrossings M states v) ≤
          ∑ v ∈ S, valueMult M v * (∏ w ∈ S.filter (fun w => v < w), (1 + valueMult M w)) := by
        refine Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left _ ?_
        have hsub : (valueSet M).filter (fun w => v < w) ⊆ S.erase v := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [Finset.mem_erase, Finset.mem_filter]
          have hav : a < v := (Finset.mem_filter.mp hv).2
          exact ⟨ne_of_gt hw.2, hw.1, lt_trans hav hw.2⟩
        have hlt : ((valueSet M).filter (fun w => v < w)).card ≤ m := by
          have hle1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv] at hle1
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
          omega
        have hih := ih v hlt
        have hfilt_eq : S.filter (fun w => v < w) = (valueSet M).filter (fun w => v < w) := by
          ext w
          simp only [hS_def, Finset.mem_filter]
          have hav : a < v := (Finset.mem_filter.mp hv).2
          constructor
          · rintro ⟨⟨hwV, _⟩, hvw⟩; exact ⟨hwV, hvw⟩
          · rintro ⟨hwV, hvw⟩; exact ⟨⟨hwV, lt_trans hav hvw⟩, hvw⟩
        rw [hfilt_eq]
        unfold tierProd at hih
        omega
      have htel := one_add_sum_mul_suffix_prod S (valueMult M)
      unfold tierProd
      rw [← hS_def]
      omega
  have ha := hup a
  have hd := downCrossings_le_succ_upCrossings M states a
  exact ⟨ha, by omega⟩

lemma sum_valueMult_eq_n {n : ℕ} (M : Market n) :
    ∑ v ∈ valueSet M, valueMult M v = n := by
  have h1 : ∑ v ∈ valueSet M, valueMult M v =
      (Finset.univ : Finset (Fin n)).card := by
    unfold valueMult
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp [valueSet]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [h1, Finset.card_fin]

lemma totalProd_eq_one_add_sum {n : ℕ} (M : Market n) :
    totalProd M = 1 + ∑ v ∈ valueSet M, valueMult M v * tierProd M v := by
  unfold totalProd tierProd
  exact (one_add_sum_mul_suffix_prod (valueSet M) (valueMult M)).symm

/-- C3: Total buyer-weighted crossing bounds `C + 1 ≤ P` and `(∑_i U(v_i)) + n + 1 ≤ P`. -/
theorem total_crossings_le {n L : ℕ} (M : Market n) (hM : ValidMarket M)
    (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n)
    (hpath : IsImprovePath M states movers) :
    totalDownCrossings M states + 1 ≤ totalProd M ∧
    totalUpCrossings M states + n + 1 ≤ totalProd M := by
  have hgroup : ∀ f : ℝ → ℕ,
      ∑ i : Fin n, f (M.value i) = ∑ v ∈ valueSet M, valueMult M v * f v := by
    intro f
    have h1 : ∑ i : Fin n, f (M.value i) =
        ∑ v ∈ valueSet M, ∑ i ∈ Finset.univ.filter (fun i : Fin n => M.value i = v), f (M.value i) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp [valueSet]
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => M.value i = v), f (M.value i)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => M.value i = v), f v :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = valueMult M v * f v := by simp [valueMult]
  have hC : totalDownCrossings M states + 1 ≤ totalProd M := by
    unfold totalDownCrossings
    rw [hgroup (downCrossings M states), totalProd_eq_one_add_sum M]
    have hle : ∑ v ∈ valueSet M, valueMult M v * downCrossings M states v ≤
        ∑ v ∈ valueSet M, valueMult M v * tierProd M v :=
      Finset.sum_le_sum fun v _ =>
        Nat.mul_le_mul_left _ (threshold_crossings_le M hM states movers hpath v).2
    omega
  have hU : totalUpCrossings M states + n + 1 ≤ totalProd M := by
    unfold totalUpCrossings
    rw [hgroup (upCrossings M states), totalProd_eq_one_add_sum M]
    have hn_eq : ∑ v ∈ valueSet M, valueMult M v = n := sum_valueMult_eq_n M
    have hle : ∑ v ∈ valueSet M, valueMult M v * (upCrossings M states v + 1) ≤
        ∑ v ∈ valueSet M, valueMult M v * tierProd M v :=
      Finset.sum_le_sum fun v _ =>
        Nat.mul_le_mul_left _ (threshold_crossings_le M hM states movers hpath v).1
    have hdist :
        ∑ v ∈ valueSet M, valueMult M v * (upCrossings M states v + 1) =
        (∑ v ∈ valueSet M, valueMult M v * upCrossings M states v) +
        ∑ v ∈ valueSet M, valueMult M v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    omega
  exact ⟨hC, hU⟩

end WalrasianAllOrNothing

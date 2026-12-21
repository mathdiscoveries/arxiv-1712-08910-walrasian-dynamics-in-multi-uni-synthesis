module

public import WalrasianAllOrNothing.Crossings
import Mathlib.Data.Finset.Interval

@[expose] public section

namespace WalrasianAllOrNothing

open Classical

/-- Immediate predecessor of step `t` among buyer `i`'s moves, when at least one earlier
    move by `i` exists. -/
lemma exists_imm_prev_move {n L : ℕ} (movers : Fin L → Fin n) (i : Fin n) {t : Fin L}
    (hex : ∃ t' : Fin L, t' < t ∧ movers t' = i) :
    ∃ t' : Fin L, t' < t ∧ movers t' = i ∧
      ∀ t'' : Fin L, t' < t'' → t'' < t → movers t'' ≠ i := by
  let S := Finset.univ.filter fun t' : Fin L => t' < t ∧ movers t' = i
  have hSne : S.Nonempty := by
    obtain ⟨t', ht', hm⟩ := hex
    exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ t', ht', hm⟩⟩
  let m := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  rw [Finset.mem_filter] at hmS
  refine ⟨m, hmS.2.1, hmS.2.2, fun t'' h1 h2 hm'' => ?_⟩
  have ht''S : t'' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t'', h2, hm''⟩
  exact not_lt_of_ge (Finset.le_max' S t'' ht''S) h1

/-- C4: Per-buyer bounds on maximal runs of bid increases and bid decreases (`≤ P(v_i)`). -/
theorem buyer_runs_le {n L : ℕ} (M : Market n) (hM : ValidMarket M)
    (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n)
    (hpath : IsImprovePath M states movers) (i : Fin n) :
    incRunCount states movers i ≤ tierProd M (M.value i) ∧
    decRunCount states movers i ≤ tierProd M (M.value i) := by
  have hU := (threshold_crossings_le M hM states movers hpath (M.value i)).1
  constructor
  · have hinc : incRunCount states movers i ≤ 1 + upCrossings M states (M.value i) := by
      unfold incRunCount upCrossings
      refine card_le_succ_of_between fun t₁ ht₁ t₂ ht₂ h12 => ?_
      rw [Finset.mem_filter] at ht₁ ht₂
      obtain ⟨t', ht'lt, hm', himm⟩ := exists_imm_prev_move movers i ⟨t₁, h12, ht₁.2.1⟩
      have hdec : states t'.succ i < states t'.castSucc i := ht₂.2.2.2 t' ht'lt hm' himm
      have ht₁_le_t' : t₁ ≤ t' := by
        by_contra hlt
        push Not at hlt
        exact himm t₁ hlt h12 ht₁.2.1
      have ht₁_lt_t' : t₁ < t' := by
        refine lt_of_le_of_ne ht₁_le_t' ?_
        intro heq; subst heq; linarith [ht₁.2.2.1]
      have hp1 : aonPrice M (states t₁.succ) < M.value i := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t₁)).2 with he | hx
        · rw [ht₁.2.1] at he; exact he.2.2.2.2.2.2
        · rw [ht₁.2.1] at hx; linarith [hx.2.2.2.2.2.1, ht₁.2.2.1]
      have hp' : M.value i < aonPrice M (states t'.castSucc) := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t')).2 with he | hx
        · rw [hm'] at he; linarith [he.2.2.2.2.2.1]
        · rw [hm'] at hx; exact hx.2.2.2.2.2.2
      have hle : t₁.succ ≤ t'.castSucc := by change t₁.val + 1 ≤ t'.val; exact ht₁_lt_t'
      obtain ⟨u, hu1, hu2, hup1, hup2⟩ :=
        exists_upCrossing_between (fun r => aonPrice M (states r)) (M.value i) hle (le_of_lt hp1) hp'
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup1, hup2⟩, ?_, ?_⟩
      · change t₁.val < u.val; simp at hu1; omega
      · change u.val < t₂.val; simp at hu2; exact lt_trans hu2 ht'lt
    omega
  · have hdec : decRunCount states movers i ≤ 1 + upCrossings M states (M.value i) := by
      unfold decRunCount upCrossings
      refine card_le_succ_of_between fun t₁ ht₁ t₂ ht₂ h12 => ?_
      rw [Finset.mem_filter] at ht₁ ht₂
      obtain ⟨t', ht'lt, hm', himm⟩ := exists_imm_prev_move movers i ⟨t₁, h12, ht₁.2.1⟩
      have hinc : states t'.castSucc i < states t'.succ i := ht₂.2.2.2 t' ht'lt hm' himm
      have ht₁_le_t' : t₁ ≤ t' := by
        by_contra hlt
        push Not at hlt
        exact himm t₁ hlt h12 ht₁.2.1
      have ht₁_lt_t' : t₁ < t' := by
        refine lt_of_le_of_ne ht₁_le_t' ?_
        intro heq; subst heq; linarith [ht₁.2.2.1]
      have hp' : aonPrice M (states t'.succ) < M.value i := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t')).2 with he | hx
        · rw [hm'] at he; exact he.2.2.2.2.2.2
        · rw [hm'] at hx; linarith [hx.2.2.2.2.2.1]
      have hp2 : M.value i < aonPrice M (states t₂.castSucc) := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t₂)).2 with he | hx
        · rw [ht₂.2.1] at he; linarith [he.2.2.2.2.2.1, ht₂.2.2.1]
        · rw [ht₂.2.1] at hx; exact hx.2.2.2.2.2.2
      have hle : t'.succ ≤ t₂.castSucc := by change t'.val + 1 ≤ t₂.val; exact ht'lt
      obtain ⟨u, hu1, hu2, hup1, hup2⟩ :=
        exists_upCrossing_between (fun r => aonPrice M (states r)) (M.value i) hle (le_of_lt hp') hp2
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup1, hup2⟩, ?_, ?_⟩
      · change t₁.val < u.val; simp at hu1; exact lt_trans ht₁_lt_t' (Nat.lt_of_succ_le hu1)
      · change u.val < t₂.val; simp at hu2; exact hu2
    omega

/-- Three-level encoding of a bid `b` relative to a candidate price `p`: `0`, `1`, or `2`. -/
noncomputable def bidCode (p b : ℝ) : ℕ :=
  if b < p then 0 else if b = p then 1 else 2

lemma bidCode_le_two (p b : ℝ) : bidCode p b ≤ 2 := by
  unfold bidCode; split_ifs <;> omega

lemma bidCode_mono (p : ℝ) {b₁ b₂ : ℝ} (h : b₁ ≤ b₂) : bidCode p b₁ ≤ bidCode p b₂ := by
  unfold bidCode
  by_cases h1 : b₁ < p
  · simp only [h1, ↓reduceIte]; split_ifs <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : b₁ = p
    · have h2' : ¬ b₂ < p := by linarith
      simp only [h2, h2', ↓reduceIte]; split_ifs <;> omega
    · have hp1 : p < b₁ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have h3 : ¬ b₂ < p := by linarith
      have h4 : ¬ b₂ = p := by linarith
      simp only [h2, h3, h4, ↓reduceIte]; omega

lemma bidCode_strict_of_straddle {p b₁ b₂ : ℝ} (h1 : b₁ ≤ p) (h2 : p ≤ b₂) (hlt : b₁ < b₂) :
    bidCode p b₁ < bidCode p b₂ := by
  unfold bidCode
  by_cases ha : b₁ < p
  · have hb : ¬ b₂ < p := not_lt.mpr h2
    simp only [ha, hb, ↓reduceIte]; split_ifs <;> omega
  · have heq : b₁ = p := le_antisymm h1 (not_lt.mp ha)
    have hb1 : ¬ b₂ < p := not_lt.mpr h2
    have hb2 : ¬ b₂ = p := by linarith
    simp only [heq, lt_irrefl, hb1, hb2, ↓reduceIte]; omega

/-- Every move of buyer `i` on a valid improvement path strictly changes buyer `i`'s bid. -/
lemma move_bid_ne {n L : ℕ} {M : Market n} (hM : ValidMarket M)
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) {t : Fin L} :
    states t.castSucc (movers t) < states t.succ (movers t) ∨
    states t.succ (movers t) < states t.castSucc (movers t) := by
  rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t)).2 with he | hx
  · exact Or.inl he.2.2.2.2.2.1
  · exact Or.inr hx.2.2.2.2.2.1

/-- Monotonicity of a monotone potential across a range with no bid drops by buyer `i`. -/
lemma bid_le_of_no_dec_between {n L : ℕ} {M : Market n}
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) (i : Fin n) {r₁ r₂ : Fin (L + 1)} (hle : r₁ ≤ r₂)
    (hnodec : ∀ t : Fin L, r₁.val ≤ t.val → t.val < r₂.val → movers t = i →
      states t.castSucc i ≤ states t.succ i) :
    states r₁ i ≤ states r₂ i := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht1, ht2, hm, hdrop⟩ := exists_bid_drop_between hpath i hle hlt
  linarith [hnodec t ht1 ht2 hm]

lemma bid_ge_of_no_inc_between {n L : ℕ} {M : Market n}
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) (i : Fin n) {r₁ r₂ : Fin (L + 1)} (hle : r₁ ≤ r₂)
    (hnoinc : ∀ t : Fin L, r₁.val ≤ t.val → t.val < r₂.val → movers t = i →
      states t.succ i ≤ states t.castSucc i) :
    states r₂ i ≤ states r₁ i := by
  suffices ∀ d : ℕ, ∀ (r₁ r₂ : Fin (L + 1)), r₂.val = r₁.val + d →
      (∀ t : Fin L, r₁.val ≤ t.val → t.val < r₂.val → movers t = i →
        states t.succ i ≤ states t.castSucc i) →
      states r₂ i ≤ states r₁ i by
    exact this (r₂.val - r₁.val) r₁ r₂ (Nat.add_sub_of_le hle).symm hnoinc
  intro d
  induction d with
  | zero =>
    intro r₁ r₂ hd _
    have heq : r₁ = r₂ := Fin.ext (by omega)
    subst heq; exact le_refl _
  | succ d ih =>
    intro r₁ r₂ hd hnoinc
    have hprev_lt : r₁.val + d < L := by have := r₂.isLt; omega
    let t : Fin L := ⟨r₁.val + d, hprev_lt⟩
    have ht_succ : t.succ = r₂ := Fin.ext (by simp [t]; omega)
    have hstep_le : states r₂ i ≤ states t.castSucc i := by
      rw [← ht_succ]
      by_cases hm : movers t = i
      · exact hnoinc t (by simp [t]) (by simp [t]; omega) hm
      · exact le_of_eq ((hpath.2 t).2.2.1 i (Ne.symm hm))
    have hih := ih r₁ t.castSucc (by simp [t]) fun u hu1 hu2 hm =>
      hnoinc u hu1 (by simp [t] at hu2; omega) hm
    exact le_trans hstep_le hih

/-- Number of bid-increasing moves by buyer `i` is bounded by `2 * |belowIdx| * incRunCount`. -/
lemma buyer_incMoves_le {n L : ℕ} {M : Market n} (hM : ValidMarket M)
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) (i : Fin n) :
    let belowIdx := (Finset.Icc 1 (maxGridIndex M)).filter fun k => gridPrice M k < M.value i
    (Finset.univ.filter fun t : Fin L =>
      movers t = i ∧ states t.castSucc i < states t.succ i).card ≤
    2 * belowIdx.card * incRunCount states movers i := by
  intro belowIdx
  let incSet := Finset.univ.filter fun t : Fin L =>
    movers t = i ∧ states t.castSucc i < states t.succ i
  let runStarts := Finset.univ.filter fun t : Fin L =>
    movers t = i ∧ states t.castSucc i < states t.succ i ∧
    ∀ t' : Fin L, t' < t → movers t' = i →
      (∀ t'' : Fin L, t' < t'' → t'' < t → movers t'' ≠ i) →
      states t'.succ i < states t'.castSucc i
  have hex_start : ∀ t ∈ incSet, ∃ r ∈ runStarts, r ≤ t ∧
      ∀ u : Fin L, r ≤ u → u ≤ t → movers u = i → states u.castSucc i < states u.succ i := by
    suffices ∀ k : ℕ, ∀ t : Fin L, t.val = k → t ∈ incSet → ∃ r ∈ runStarts, r ≤ t ∧
        ∀ u : Fin L, r ≤ u → u ≤ t → movers u = i → states u.castSucc i < states u.succ i by
      intro t ht; exact this t.val t rfl ht
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t htk ht
      by_cases hst : t ∈ runStarts
      · refine ⟨t, hst, le_refl t, fun u h1 h2 _ => ?_⟩
        have heq : u = t := le_antisymm h2 h1
        subst heq; exact (Finset.mem_filter.mp ht).2.2
      · rw [Finset.mem_filter] at ht
        have hnot : ¬ (∀ t' : Fin L, t' < t → movers t' = i →
            (∀ t'' : Fin L, t' < t'' → t'' < t → movers t'' ≠ i) →
            states t'.succ i < states t'.castSucc i) := by
          intro hall; exact hst (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.2.1, ht.2.2, hall⟩)
        push Not at hnot
        obtain ⟨t', ht'lt, hm', himm, hge'⟩ := hnot
        have hinc' : states t'.castSucc i < states t'.succ i := by
          rcases move_bid_ne hM hpath (t := t') with h1 | h2
          · rw [hm'] at h1; exact h1
          · rw [hm'] at h2; linarith
        obtain ⟨r, hrS, hrt', hall'⟩ :=
          ih t'.val (by rw [← htk]; exact ht'lt) t' rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ t', hm', hinc'⟩)
        refine ⟨r, hrS, le_trans hrt' (le_of_lt ht'lt), fun u hru hut hmu => ?_⟩
        by_cases hut' : u ≤ t'
        · exact hall' u hru hut' hmu
        · push Not at hut'
          by_cases hu_eq : u = t
          · subst hu_eq; exact ht.2.2
          · exact absurd hmu (himm u hut' (lt_of_le_of_ne hut hu_eq))
  -- Map each t ∈ incSet to the greatest r ∈ runStarts with r ≤ t.
  let startOf : Fin L → Fin L := fun t =>
    if h : (runStarts.filter (· ≤ t)).Nonempty then (runStarts.filter (· ≤ t)).max' h else t
  have hmaps : ∀ t ∈ incSet, startOf t ∈ runStarts := by
    intro t ht
    obtain ⟨r, hrS, hrt, _⟩ := hex_start t ht
    have hne : (runStarts.filter (· ≤ t)).Nonempty :=
      ⟨r, Finset.mem_filter.mpr ⟨hrS, hrt⟩⟩
    simp only [startOf, hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
  have hfiber_nodec : ∀ r ∈ runStarts, ∀ t ∈ incSet, startOf t = r →
      r ≤ t ∧ ∀ u : Fin L, r ≤ u → u ≤ t → movers u = i →
        states u.castSucc i < states u.succ i := by
    intro r hrS t ht hst
    obtain ⟨r₀, hr₀S, hr₀t, hall₀⟩ := hex_start t ht
    have hne : (runStarts.filter (· ≤ t)).Nonempty :=
      ⟨r₀, Finset.mem_filter.mpr ⟨hr₀S, hr₀t⟩⟩
    have hr_eq : r = (runStarts.filter (· ≤ t)).max' hne := by
      simpa [startOf, hne, ↓reduceDIte] using hst.symm
    have hrt : r ≤ t := by
      rw [hr_eq]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hr₀_le_r : r₀ ≤ r := by
      rw [hr_eq]; exact Finset.le_max' _ r₀ (Finset.mem_filter.mpr ⟨hr₀S, hr₀t⟩)
    exact ⟨hrt, fun u hru hut hmu => hall₀ u (le_trans hr₀_le_r hru) hut hmu⟩
  have hcard_part : incSet.card = ∑ r ∈ runStarts, (incSet.filter (fun t => startOf t = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  change incSet.card ≤ 2 * belowIdx.card * runStarts.card
  rw [hcard_part]
  calc ∑ r ∈ runStarts, (incSet.filter (fun t => startOf t = r)).card
      ≤ ∑ _r ∈ runStarts, (2 * belowIdx.card) := by
        refine Finset.sum_le_sum fun r hr => ?_
        let Φ : Fin (L + 1) → ℕ := fun s => ∑ k ∈ belowIdx, bidCode (gridPrice M k) (states s i)
        have hΦ_le : ∀ s, Φ s ≤ 2 * belowIdx.card := fun s => by
          calc Φ s ≤ ∑ _k ∈ belowIdx, 2 := Finset.sum_le_sum fun k _ => bidCode_le_two _ _
            _ = belowIdx.card * 2 := by simp
            _ = 2 * belowIdx.card := by ring
        have hΦ_step : ∀ t ∈ incSet, Φ t.castSucc < Φ t.succ := by
          intro t ht
          rw [Finset.mem_filter] at ht
          have hent : aonPrice M (states t.succ) < M.value i ∧
              states t.castSucc i ≤ aonPrice M (states t.succ) ∧
              aonPrice M (states t.succ) ≤ states t.succ i := by
            rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t)).2 with he | hx
            · rw [ht.2.1] at he
              exact ⟨he.2.2.2.2.2.2, le_trans he.2.2.1 he.2.2.2.1, he.2.2.2.2.1⟩
            · rw [ht.2.1] at hx; linarith [hx.2.2.2.2.2.1, ht.2.2]
          let k₀ := minEFIndex M (states t.succ)
          have hk₀_mem : k₀ ∈ belowIdx := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨(minEFIndex_spec hM _).1, minEFIndex_le_maxGridIndex hM _⟩, hent.1⟩
          refine Finset.sum_lt_sum (fun k _ => bidCode_mono _ (le_of_lt ht.2.2)) ⟨k₀, hk₀_mem, ?_⟩
          exact bidCode_strict_of_straddle hent.2.1 hent.2.2 ht.2.2
        -- Inject fiber into Finset.range (2 * belowIdx.card) via t ↦ Φ t.castSucc.
        have hinj : Set.InjOn (fun t : Fin L => Φ t.castSucc)
            (incSet.filter (fun t => startOf t = r) : Set (Fin L)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          by_contra hne
          have hlt_or : t₁ < t₂ ∨ t₂ < t₁ := lt_or_gt_of_ne hne
          suffices ∀ a b : Fin L, a ∈ incSet.filter (fun t => startOf t = r) →
              b ∈ incSet.filter (fun t => startOf t = r) → a < b → Φ a.castSucc < Φ b.castSucc by
            rcases hlt_or with h | h
            · exact ne_of_lt (this t₁ t₂ ht₁ ht₂ h) heq
            · exact ne_of_gt (this t₂ t₁ ht₂ ht₁ h) heq
          intro a b ha hb hab
          rw [Finset.mem_filter] at ha hb
          have ha_lt := hΦ_step a ha.1
          have hb_info := hfiber_nodec r hr b hb.1 hb.2
          have ha_info := hfiber_nodec r hr a ha.1 ha.2
          have hle_bid : states a.succ i ≤ states b.castSucc i := by
            refine bid_le_of_no_dec_between hpath i (by change a.val + 1 ≤ b.val; exact hab) ?_
            intro u hu1 hu2 hmu
            have hru : r ≤ u := le_trans ha_info.1 (le_of_lt (by change a.val < u.val; simp at hu1; omega))
            have hub : u ≤ b := le_of_lt (by change u.val < b.val; simp at hu2; exact hu2)
            exact le_of_lt (hb_info.2 u hru hub hmu)
          have hle_Φ : Φ a.succ ≤ Φ b.castSucc :=
            Finset.sum_le_sum fun k _ => bidCode_mono _ hle_bid
          exact lt_of_lt_of_le ha_lt hle_Φ
        have hmaps_range : ∀ t ∈ incSet.filter (fun t => startOf t = r),
            Φ t.castSucc ∈ Finset.range (2 * belowIdx.card) := by
          intro t ht
          rw [Finset.mem_filter] at ht
          rw [Finset.mem_range]
          exact lt_of_lt_of_le (hΦ_step t ht.1) (hΦ_le t.succ)
        calc (incSet.filter (fun t => startOf t = r)).card
            ≤ (Finset.range (2 * belowIdx.card)).card :=
              Finset.card_le_card_of_injOn (fun t => Φ t.castSucc) hmaps_range hinj
          _ = 2 * belowIdx.card := Finset.card_range _
    _ = runStarts.card * (2 * belowIdx.card) := by simp
    _ = 2 * belowIdx.card * runStarts.card := by ring

/-- Number of bid-decreasing moves by buyer `i` is bounded by `2 * |aboveIdx| * decRunCount`. -/
lemma buyer_decMoves_le {n L : ℕ} {M : Market n} (hM : ValidMarket M)
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) (i : Fin n) :
    let aboveIdx := (Finset.Icc 1 (maxGridIndex M)).filter fun k => M.value i < gridPrice M k
    (Finset.univ.filter fun t : Fin L =>
      movers t = i ∧ states t.succ i < states t.castSucc i).card ≤
    2 * aboveIdx.card * decRunCount states movers i := by
  intro aboveIdx
  let decSet := Finset.univ.filter fun t : Fin L =>
    movers t = i ∧ states t.succ i < states t.castSucc i
  let runStarts := Finset.univ.filter fun t : Fin L =>
    movers t = i ∧ states t.succ i < states t.castSucc i ∧
    ∀ t' : Fin L, t' < t → movers t' = i →
      (∀ t'' : Fin L, t' < t'' → t'' < t → movers t'' ≠ i) →
      states t'.castSucc i < states t'.succ i
  have hex_start : ∀ t ∈ decSet, ∃ r ∈ runStarts, r ≤ t ∧
      ∀ u : Fin L, r ≤ u → u ≤ t → movers u = i → states u.succ i < states u.castSucc i := by
    suffices ∀ k : ℕ, ∀ t : Fin L, t.val = k → t ∈ decSet → ∃ r ∈ runStarts, r ≤ t ∧
        ∀ u : Fin L, r ≤ u → u ≤ t → movers u = i → states u.succ i < states u.castSucc i by
      intro t ht; exact this t.val t rfl ht
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t htk ht
      by_cases hst : t ∈ runStarts
      · refine ⟨t, hst, le_refl t, fun u h1 h2 _ => ?_⟩
        have heq : u = t := le_antisymm h2 h1
        subst heq; exact (Finset.mem_filter.mp ht).2.2
      · rw [Finset.mem_filter] at ht
        have hnot : ¬ (∀ t' : Fin L, t' < t → movers t' = i →
            (∀ t'' : Fin L, t' < t'' → t'' < t → movers t'' ≠ i) →
            states t'.castSucc i < states t'.succ i) := by
          intro hall; exact hst (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.2.1, ht.2.2, hall⟩)
        push Not at hnot
        obtain ⟨t', ht'lt, hm', himm, hge'⟩ := hnot
        have hdec' : states t'.succ i < states t'.castSucc i := by
          rcases move_bid_ne hM hpath (t := t') with h1 | h2
          · rw [hm'] at h1; linarith
          · rw [hm'] at h2; exact h2
        obtain ⟨r, hrS, hrt', hall'⟩ :=
          ih t'.val (by rw [← htk]; exact ht'lt) t' rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ t', hm', hdec'⟩)
        refine ⟨r, hrS, le_trans hrt' (le_of_lt ht'lt), fun u hru hut hmu => ?_⟩
        by_cases hut' : u ≤ t'
        · exact hall' u hru hut' hmu
        · push Not at hut'
          by_cases hu_eq : u = t
          · subst hu_eq; exact ht.2.2
          · exact absurd hmu (himm u hut' (lt_of_le_of_ne hut hu_eq))
  let startOf : Fin L → Fin L := fun t =>
    if h : (runStarts.filter (· ≤ t)).Nonempty then (runStarts.filter (· ≤ t)).max' h else t
  have hmaps : ∀ t ∈ decSet, startOf t ∈ runStarts := by
    intro t ht
    obtain ⟨r, hrS, hrt, _⟩ := hex_start t ht
    have hne : (runStarts.filter (· ≤ t)).Nonempty :=
      ⟨r, Finset.mem_filter.mpr ⟨hrS, hrt⟩⟩
    simp only [startOf, hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
  have hfiber_noinc : ∀ r ∈ runStarts, ∀ t ∈ decSet, startOf t = r →
      r ≤ t ∧ ∀ u : Fin L, r ≤ u → u ≤ t → movers u = i →
        states u.succ i < states u.castSucc i := by
    intro r hrS t ht hst
    obtain ⟨r₀, hr₀S, hr₀t, hall₀⟩ := hex_start t ht
    have hne : (runStarts.filter (· ≤ t)).Nonempty :=
      ⟨r₀, Finset.mem_filter.mpr ⟨hr₀S, hr₀t⟩⟩
    have hr_eq : r = (runStarts.filter (· ≤ t)).max' hne := by
      simpa [startOf, hne, ↓reduceDIte] using hst.symm
    have hrt : r ≤ t := by
      rw [hr_eq]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hr₀_le_r : r₀ ≤ r := by
      rw [hr_eq]; exact Finset.le_max' _ r₀ (Finset.mem_filter.mpr ⟨hr₀S, hr₀t⟩)
    exact ⟨hrt, fun u hru hut hmu => hall₀ u (le_trans hr₀_le_r hru) hut hmu⟩
  have hcard_part : decSet.card = ∑ r ∈ runStarts, (decSet.filter (fun t => startOf t = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  change decSet.card ≤ 2 * aboveIdx.card * runStarts.card
  rw [hcard_part]
  calc ∑ r ∈ runStarts, (decSet.filter (fun t => startOf t = r)).card
      ≤ ∑ _r ∈ runStarts, (2 * aboveIdx.card) := by
        refine Finset.sum_le_sum fun r hr => ?_
        let Ψ : Fin (L + 1) → ℕ := fun s => ∑ k ∈ aboveIdx, (2 - bidCode (gridPrice M k) (states s i))
        have hΨ_le : ∀ s, Ψ s ≤ 2 * aboveIdx.card := fun s => by
          calc Ψ s ≤ ∑ _k ∈ aboveIdx, 2 := Finset.sum_le_sum fun k _ => by omega
            _ = aboveIdx.card * 2 := by simp
            _ = 2 * aboveIdx.card := by ring
        have hΨ_step : ∀ t ∈ decSet, Ψ t.castSucc < Ψ t.succ := by
          intro t ht
          rw [Finset.mem_filter] at ht
          have hexit : M.value i < aonPrice M (states t.castSucc) ∧
              states t.succ i ≤ aonPrice M (states t.castSucc) ∧
              aonPrice M (states t.castSucc) ≤ states t.castSucc i := by
            rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t)).2 with he | hx
            · rw [ht.2.1] at he; linarith [he.2.2.2.2.2.1, ht.2.2]
            · rw [ht.2.1] at hx
              exact ⟨hx.2.2.2.2.2.2, le_trans hx.2.2.1 hx.2.2.2.1, hx.2.2.2.2.1⟩
          let k₀ := minEFIndex M (states t.castSucc)
          have hk₀_mem : k₀ ∈ aboveIdx := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨(minEFIndex_spec hM _).1, minEFIndex_le_maxGridIndex hM _⟩, hexit.1⟩
          refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, hk₀_mem, ?_⟩
          · have hm := bidCode_mono (gridPrice M k) (le_of_lt ht.2.2)
            have h2 := bidCode_le_two (gridPrice M k) (states t.castSucc i)
            omega
          · have hst : bidCode (gridPrice M k₀) (states t.succ i) <
                bidCode (gridPrice M k₀) (states t.castSucc i) :=
              bidCode_strict_of_straddle hexit.2.1 hexit.2.2 ht.2.2
            have h2 := bidCode_le_two (gridPrice M k₀) (states t.castSucc i)
            omega
        have hinj : Set.InjOn (fun t : Fin L => Ψ t.castSucc)
            (decSet.filter (fun t => startOf t = r) : Set (Fin L)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          by_contra hne
          have hlt_or : t₁ < t₂ ∨ t₂ < t₁ := lt_or_gt_of_ne hne
          suffices ∀ a b : Fin L, a ∈ decSet.filter (fun t => startOf t = r) →
              b ∈ decSet.filter (fun t => startOf t = r) → a < b → Ψ a.castSucc < Ψ b.castSucc by
            rcases hlt_or with h | h
            · exact ne_of_lt (this t₁ t₂ ht₁ ht₂ h) heq
            · exact ne_of_gt (this t₂ t₁ ht₂ ht₁ h) heq
          intro a b ha hb hab
          rw [Finset.mem_filter] at ha hb
          have ha_lt := hΨ_step a ha.1
          have hb_info := hfiber_noinc r hr b hb.1 hb.2
          have ha_info := hfiber_noinc r hr a ha.1 ha.2
          have hge_bid : states b.castSucc i ≤ states a.succ i := by
            refine bid_ge_of_no_inc_between hpath i (by change a.val + 1 ≤ b.val; exact hab) ?_
            intro u hu1 hu2 hmu
            have hru : r ≤ u := le_trans ha_info.1 (le_of_lt (by change a.val < u.val; simp at hu1; omega))
            have hub : u ≤ b := le_of_lt (by change u.val < b.val; simp at hu2; exact hu2)
            exact le_of_lt (hb_info.2 u hru hub hmu)
          have hle_Ψ : Ψ a.succ ≤ Ψ b.castSucc :=
            Finset.sum_le_sum fun k _ => by
              have hm := bidCode_mono (gridPrice M k) hge_bid
              have h2 := bidCode_le_two (gridPrice M k) (states a.succ i)
              omega
          exact lt_of_lt_of_le ha_lt hle_Ψ
        have hmaps_range : ∀ t ∈ decSet.filter (fun t => startOf t = r),
            Ψ t.castSucc ∈ Finset.range (2 * aboveIdx.card) := by
          intro t ht
          rw [Finset.mem_filter] at ht
          rw [Finset.mem_range]
          exact lt_of_lt_of_le (hΨ_step t ht.1) (hΨ_le t.succ)
        calc (decSet.filter (fun t => startOf t = r)).card
            ≤ (Finset.range (2 * aboveIdx.card)).card :=
              Finset.card_le_card_of_injOn (fun t => Ψ t.castSucc) hmaps_range hinj
          _ = 2 * aboveIdx.card := Finset.card_range _
    _ = runStarts.card * (2 * aboveIdx.card) := by simp
    _ = 2 * aboveIdx.card * runStarts.card := by ring

lemma two_le_totalProd {n : ℕ} {M : Market n} (hM : ValidMarket M) : 2 ≤ totalProd M := by
  have hne : (valueSet M).Nonempty := ⟨M.value ⟨0, hM.1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨v₀, hv₀⟩ := hne
  have hpos : ∀ v ∈ valueSet M, 1 ≤ 1 + valueMult M v := fun _ _ => Nat.le_add_right 1 _
  have hm0 : 1 ≤ valueMult M v₀ := by
    rw [valueSet, Finset.mem_image] at hv₀
    obtain ⟨i, _, rfl⟩ := hv₀
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  unfold totalProd
  rw [← Finset.mul_prod_erase _ _ hv₀]
  have hrest : 1 ≤ ∏ v ∈ (valueSet M).erase v₀, (1 + valueMult M v) :=
    Finset.one_le_prod fun v hv => hpos v (Finset.mem_of_mem_erase hv)
  nlinarith

lemma path_length_le {n L : ℕ} {M : Market n} (hM : ValidMarket M)
    {states : Fin (L + 1) → Fin n → ℝ} {movers : Fin L → Fin n}
    (hpath : IsImprovePath M states movers) :
    L ≤ 2 * maxGridIndex M * (totalProd M - 1) := by
  have hpart : L = ∑ i : Fin n,
      ((Finset.univ.filter fun t : Fin L =>
          movers t = i ∧ states t.castSucc i < states t.succ i).card +
       (Finset.univ.filter fun t : Fin L =>
          movers t = i ∧ states t.succ i < states t.castSucc i).card) := by
    have hdisj : ∀ i : Fin n,
        Disjoint
          (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.castSucc i < states t.succ i)
          (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.succ i < states t.castSucc i) := by
      intro i
      rw [Finset.disjoint_left]
      intro t h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith
    have hunion : ∀ i : Fin n,
        (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.castSucc i < states t.succ i) ∪
        (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.succ i < states t.castSucc i) =
        Finset.univ.filter (fun t : Fin L => movers t = i) := by
      intro i
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      · intro hm
        rcases move_bid_ne hM hpath (t := t) with h1 | h2
        · rw [hm] at h1; exact Or.inl ⟨hm, h1⟩
        · rw [hm] at h2; exact Or.inr ⟨hm, h2⟩
    have hsum : ∑ i : Fin n,
        ((Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.castSucc i < states t.succ i).card +
         (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.succ i < states t.castSucc i).card) =
        ∑ i : Fin n, (Finset.univ.filter (fun t : Fin L => movers t = i)).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_union_of_disjoint (hdisj i), hunion i]
    rw [hsum, ← Finset.card_biUnion]
    · have : Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun t : Fin L => movers t = i)) =
          Finset.univ := by ext t; simp
      rw [this, Finset.card_fin]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hij (h1.2.symm.trans h2.2)
  rw [hpart]
  have hper_buyer : ∀ i : Fin n,
      (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.castSucc i < states t.succ i).card +
      (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.succ i < states t.castSucc i).card ≤
      2 * maxGridIndex M * (1 + upCrossings M states (M.value i)) := by
    intro i
    let belowIdx := (Finset.Icc 1 (maxGridIndex M)).filter fun k => gridPrice M k < M.value i
    let aboveIdx := (Finset.Icc 1 (maxGridIndex M)).filter fun k => M.value i < gridPrice M k
    have hdisj : Disjoint belowIdx aboveIdx := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith
    have hsub : belowIdx ∪ aboveIdx ⊆ Finset.Icc 1 (maxGridIndex M) := by
      intro k hk
      rw [Finset.mem_union] at hk
      rcases hk with h | h <;> exact (Finset.mem_filter.mp h).1
    have hba : belowIdx.card + aboveIdx.card ≤ maxGridIndex M := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (belowIdx ∪ aboveIdx).card ≤ (Finset.Icc 1 (maxGridIndex M)).card := Finset.card_le_card hsub
        _ = maxGridIndex M := by simp
    have hinc_runs : incRunCount states movers i ≤ 1 + upCrossings M states (M.value i) := by
      unfold incRunCount upCrossings
      refine card_le_succ_of_between fun t₁ ht₁ t₂ ht₂ h12 => ?_
      rw [Finset.mem_filter] at ht₁ ht₂
      obtain ⟨t', ht'lt, hm', himm⟩ := exists_imm_prev_move movers i ⟨t₁, h12, ht₁.2.1⟩
      have hdec : states t'.succ i < states t'.castSucc i := ht₂.2.2.2 t' ht'lt hm' himm
      have ht₁_lt_t' : t₁ < t' := by
        have hle : t₁ ≤ t' := by
          by_contra hlt; push Not at hlt; exact himm t₁ hlt h12 ht₁.2.1
        refine lt_of_le_of_ne hle fun heq => ?_
        subst heq; linarith [ht₁.2.2.1]
      have hp1 : aonPrice M (states t₁.succ) < M.value i := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t₁)).2 with he | hx
        · rw [ht₁.2.1] at he; exact he.2.2.2.2.2.2
        · rw [ht₁.2.1] at hx; linarith [hx.2.2.2.2.2.1, ht₁.2.2.1]
      have hp' : M.value i < aonPrice M (states t'.castSucc) := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t')).2 with he | hx
        · rw [hm'] at he; linarith [he.2.2.2.2.2.1]
        · rw [hm'] at hx; exact hx.2.2.2.2.2.2
      obtain ⟨u, hu1, hu2, hup1, hup2⟩ :=
        exists_upCrossing_between (fun r => aonPrice M (states r)) (M.value i)
          (by change t₁.val + 1 ≤ t'.val; exact ht₁_lt_t') (le_of_lt hp1) hp'
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup1, hup2⟩, ?_, ?_⟩
      · change t₁.val < u.val; simp at hu1; omega
      · change u.val < t₂.val; simp at hu2; exact lt_trans hu2 ht'lt
    have hdec_runs : decRunCount states movers i ≤ 1 + upCrossings M states (M.value i) := by
      unfold decRunCount upCrossings
      refine card_le_succ_of_between fun t₁ ht₁ t₂ ht₂ h12 => ?_
      rw [Finset.mem_filter] at ht₁ ht₂
      obtain ⟨t', ht'lt, hm', himm⟩ := exists_imm_prev_move movers i ⟨t₁, h12, ht₁.2.1⟩
      have hinc : states t'.castSucc i < states t'.succ i := ht₂.2.2.2 t' ht'lt hm' himm
      have ht₁_lt_t' : t₁ < t' := by
        have hle : t₁ ≤ t' := by
          by_contra hlt; push Not at hlt; exact himm t₁ hlt h12 ht₁.2.1
        refine lt_of_le_of_ne hle fun heq => ?_
        subst heq; linarith [ht₁.2.2.1]
      have hp' : aonPrice M (states t'.succ) < M.value i := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t')).2 with he | hx
        · rw [hm'] at he; exact he.2.2.2.2.2.2
        · rw [hm'] at hx; linarith [hx.2.2.2.2.2.1]
      have hp2 : M.value i < aonPrice M (states t₂.castSucc) := by
        rcases (strictImprove_is_strictBestResponse M hM _ _ _ (hpath.2 t₂)).2 with he | hx
        · rw [ht₂.2.1] at he; linarith [he.2.2.2.2.2.1, ht₂.2.2.1]
        · rw [ht₂.2.1] at hx; exact hx.2.2.2.2.2.2
      obtain ⟨u, hu1, hu2, hup1, hup2⟩ :=
        exists_upCrossing_between (fun r => aonPrice M (states r)) (M.value i)
          (by change t'.val + 1 ≤ t₂.val; exact ht'lt) (le_of_lt hp') hp2
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup1, hup2⟩, ?_, ?_⟩
      · change t₁.val < u.val; simp at hu1; exact lt_trans ht₁_lt_t' (Nat.lt_of_succ_le hu1)
      · change u.val < t₂.val; simp at hu2; exact hu2
    have h1 := buyer_incMoves_le hM hpath i
    have h2 := buyer_decMoves_le hM hpath i
    dsimp only at h1 h2
    calc _ ≤ 2 * belowIdx.card * incRunCount states movers i +
             2 * aboveIdx.card * decRunCount states movers i := Nat.add_le_add h1 h2
      _ ≤ 2 * belowIdx.card * (1 + upCrossings M states (M.value i)) +
          2 * aboveIdx.card * (1 + upCrossings M states (M.value i)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hinc_runs) (Nat.mul_le_mul_left _ hdec_runs)
      _ = 2 * (belowIdx.card + aboveIdx.card) * (1 + upCrossings M states (M.value i)) := by ring
      _ ≤ 2 * maxGridIndex M * (1 + upCrossings M states (M.value i)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hba)
  have hsum_le : ∑ i : Fin n,
      ((Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.castSucc i < states t.succ i).card +
       (Finset.univ.filter fun t : Fin L => movers t = i ∧ states t.succ i < states t.castSucc i).card) ≤
      2 * maxGridIndex M * (n + totalUpCrossings M states) := by
    calc _ ≤ ∑ i : Fin n, 2 * maxGridIndex M * (1 + upCrossings M states (M.value i)) :=
          Finset.sum_le_sum fun i _ => hper_buyer i
      _ = 2 * maxGridIndex M * ∑ i : Fin n, (1 + upCrossings M states (M.value i)) := by
          rw [← Finset.mul_sum]
      _ = 2 * maxGridIndex M * (n + totalUpCrossings M states) := by
          rw [Finset.sum_add_distrib]; simp [totalUpCrossings]
  have hU := (total_crossings_le M hM states movers hpath).2
  have hP2 := two_le_totalProd hM
  refine le_trans hsum_le (Nat.mul_le_mul_left _ ?_)
  omega

/-- C5: Every valid improvement path has length at most `2 K (P - 1)`, and every nonnegative
    initial profile reaches a pure Nash equilibrium in at most `2 K (P - 1)` moves. -/
theorem path_length_le_and_nash_termination {n : ℕ} (M : Market n) (hM : ValidMarket M) :
    1 ≤ maxGridIndex M ∧ 2 ≤ totalProd M ∧
    (∀ (L : ℕ) (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n),
      IsImprovePath M states movers → L ≤ 2 * maxGridIndex M * (totalProd M - 1)) ∧
    (∀ s₀ : Fin n → ℝ, NonnegBids s₀ →
      ∃ (L : ℕ) (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n),
        IsImprovePath M states movers ∧ states 0 = s₀ ∧
        L ≤ 2 * maxGridIndex M * (totalProd M - 1) ∧
        IsPureNashEquilibrium M (states (Fin.last L))) := by
  refine ⟨(maxGridIndex_spec hM).1, two_le_totalProd hM,
    fun L states movers hpath => path_length_le hM hpath, ?_⟩
  intro s₀ hs₀
  let B := 2 * maxGridIndex M * (totalProd M - 1)
  let Reach := (Finset.range (B + 1)).filter fun L : ℕ =>
    ∃ (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n),
      IsImprovePath M states movers ∧ states 0 = s₀
  have h0_mem : 0 ∈ Reach := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ B),
      fun _ => s₀, Fin.elim0, ⟨hs₀, fun t => Fin.elim0 t⟩, rfl⟩
  let Lm := Reach.max' ⟨0, h0_mem⟩
  have hLm_mem := Finset.max'_mem Reach ⟨0, h0_mem⟩
  rw [Finset.mem_filter] at hLm_mem
  obtain ⟨states, movers, hpath, hstart⟩ := hLm_mem.2
  have hLm_le : Lm ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hLm_mem.1)
  have hnonneg_last : NonnegBids (states (Fin.last Lm)) := by
    have haux : ∀ (k : ℕ) (st : Fin (k + 1) → Fin n → ℝ) (mv : Fin k → Fin n),
        IsImprovePath M st mv → NonnegBids (st (Fin.last k)) := by
      intro k st mv hp
      cases k with
      | zero => exact hp.1
      | succ k' => exact (hp.2 (Fin.last k')).2.1
    exact haux Lm states movers hpath
  have hnash : IsPureNashEquilibrium M (states (Fin.last Lm)) := by
    refine ⟨hnonneg_last, fun i b hb => ?_⟩
    by_contra hlt
    push Not at hlt
    let s_next := Function.update (states (Fin.last Lm)) i b
    have hs_next_nn : NonnegBids s_next := fun j => by
      by_cases hj : j = i
      · subst hj; simpa [s_next] using hb
      · simp [s_next, Function.update_of_ne hj, hnonneg_last j]
    have hstep_last : IsStrictImproveStep M (states (Fin.last Lm)) s_next i :=
      ⟨hnonneg_last, hs_next_nn, fun j hj => Function.update_of_ne hj _ _, hlt⟩
    let states' : Fin (Lm + 2) → Fin n → ℝ := Fin.lastCases s_next states
    let movers' : Fin (Lm + 1) → Fin n := Fin.lastCases i movers
    have hpath' : IsImprovePath M states' movers' := by
      refine ⟨?_, ?_⟩
      · have h0' : states' 0 = states 0 := by
          change Fin.lastCases s_next states (Fin.castSucc (0 : Fin (Lm + 1))) = states 0
          exact Fin.lastCases_castSucc 0
        rw [h0']; exact hpath.1
      · intro t
        refine Fin.lastCases ?_ ?_ t
        · have hc : states' (Fin.last Lm).castSucc = states (Fin.last Lm) :=
            Fin.lastCases_castSucc (Fin.last Lm)
          have hs : states' (Fin.last Lm).succ = s_next := by
            have : (Fin.last Lm).succ = Fin.last (Lm + 1) := rfl
            rw [this]; exact Fin.lastCases_last
          have hm : movers' (Fin.last Lm) = i := Fin.lastCases_last
          rw [hc, hs, hm]; exact hstep_last
        · intro t₀
          have hc : states' t₀.castSucc.castSucc = states t₀.castSucc :=
            Fin.lastCases_castSucc t₀.castSucc
          have hs : states' t₀.castSucc.succ = states t₀.succ := by
            have : t₀.castSucc.succ = t₀.succ.castSucc := rfl
            rw [this]; exact Fin.lastCases_castSucc t₀.succ
          have hm : movers' t₀.castSucc = movers t₀ := Fin.lastCases_castSucc t₀
          rw [hc, hs, hm]; exact hpath.2 t₀
    have hstart' : states' 0 = s₀ := by
      have h0' : states' 0 = states 0 := by
        change Fin.lastCases s_next states (Fin.castSucc (0 : Fin (Lm + 1))) = states 0
        exact Fin.lastCases_castSucc 0
      rw [h0', hstart]
    have hlen' : Lm + 1 ≤ B := path_length_le hM hpath'
    have hmem' : Lm + 1 ∈ Reach :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlen'), states', movers', hpath', hstart'⟩
    have hle' := Finset.le_max' Reach (Lm + 1) hmem'
    omega
  exact ⟨Lm, states, movers, hpath, hstart, hLm_le, hnash⟩

end WalrasianAllOrNothing

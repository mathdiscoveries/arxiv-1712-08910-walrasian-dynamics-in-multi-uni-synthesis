module

public import WalrasianAllOrNothing.Tightness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace WalrasianAllOrNothing

open Classical

/-!
# Existence, AM-GM Upper Bound, and Asymptotic Order of `F(n, d)` (`C7`, `C8`)

Section 6 of the proof:
- AM-GM bound `∏_{v ∈ S} (1 + c v) ≤ (1 + n / d)^d` proved directly via `Real.add_one_le_exp`
  and `Real.exp_sum`.
- Attainment and exact maximum characterization of `maxDownwardCrossings n d` (`C7`).
- `(n + 1)`-scaled subgroup splitting preserving strict integer separation, yielding
  explicit integer-market two-bid tie-free paths with exactly `d` distinct values and
  `1 + C ≥ (1 + k)^r`, uniform logarithmic order `(d/64) log(1 + n/d) ≤ log(1 + F(n,d)) ≤ d log(1 + n/d)`,
  and fixed-`d` polynomial order `(n/(8d))^d ≤ 1 + F(n,d) ≤ (2n/d)^d` (`C8`).
-/

/-- AM-GM bound for `∏_{v ∈ S} (1 + c v)` via `x ≤ exp(x - 1)`. -/
lemma prod_one_add_le_amgm (S : Finset ℝ) (c : ℝ → ℕ) {n d : ℕ}
    (hcard : S.card = d) (hd : 1 ≤ d) (hsum : ∑ v ∈ S, c v = n) :
    ((∏ v ∈ S, (1 + c v) : ℕ) : ℝ) ≤ (1 + (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  let A : ℝ := 1 + (n : ℝ) / (d : ℝ)
  have hA_pos : 0 < A := by
    have : 0 ≤ (n : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg n) (le_of_lt hd_pos)
    linarith
  have hAd_pos : 0 < A ^ d := pow_pos hA_pos d
  have hsum_x : ∑ v ∈ S, ((1 + (c v : ℝ)) / A - 1) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hdiv_sum : ∑ v ∈ S, (1 + (c v : ℝ)) / A = (∑ v ∈ S, (1 + (c v : ℝ))) / A := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hsumR : (∑ v ∈ S, (c v : ℝ)) = (n : ℝ) := by exact_mod_cast hsum
    rw [hsumR]
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hnum : (d : ℝ) + (n : ℝ) = (d : ℝ) * A := by
      unfold A; field_simp [hd_ne]
    rw [hnum, mul_div_cancel_right₀ _ hA_ne, sub_self]
  have hprod_le_exp : ∀ (T : Finset ℝ) (f g : ℝ → ℝ),
      (∀ v ∈ T, 0 ≤ f v) → (∀ v ∈ T, f v ≤ g v) →
      (0 ≤ ∏ v ∈ T, f v) ∧ (∏ v ∈ T, f v ≤ ∏ v ∈ T, g v) := by
    intro T f g
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a s ha ih =>
      intro hf hfg
      have hsub := ih (fun v hv => hf v (Finset.mem_insert_of_mem hv))
        (fun v hv => hfg v (Finset.mem_insert_of_mem hv))
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfga := hfg a (Finset.mem_insert_self a s)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact ⟨mul_nonneg hfa hsub.1,
        mul_le_mul hfga hsub.2 hsub.1 (le_trans hfa hfga)⟩
  have hprod_le_one : ∏ v ∈ S, ((1 + (c v : ℝ)) / A) ≤ 1 := by
    calc ∏ v ∈ S, ((1 + (c v : ℝ)) / A)
        ≤ ∏ v ∈ S, Real.exp ((1 + (c v : ℝ)) / A - 1) := by
          refine (hprod_le_exp S _ _ (fun v _ => div_nonneg (by positivity) (le_of_lt hA_pos)) fun v _ => ?_).2
          have h := Real.add_one_le_exp ((1 + (c v : ℝ)) / A - 1)
          linarith
      _ = Real.exp (∑ v ∈ S, ((1 + (c v : ℝ)) / A - 1)) := (Real.exp_sum S _).symm
      _ = Real.exp 0 := by rw [hsum_x]
      _ = 1 := Real.exp_zero
  have hprod_div : ∏ v ∈ S, ((1 + (c v : ℝ)) / A) = (∏ v ∈ S, (1 + (c v : ℝ))) / A ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
  rw [hprod_div, div_le_one hAd_pos] at hprod_le_one
  have hcast : ((∏ v ∈ S, (1 + c v) : ℕ) : ℝ) = ∏ v ∈ S, (1 + (c v : ℝ)) := by
    push_cast; rfl
  rw [hcast]
  exact hprod_le_one

lemma attainable_zero (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    IsAttainableDownCount n d 0 := by
  let M : Market n := {
    supply := 1
    tick := 1
    budget := fun _ => 1
    value := fun i => ((min i.val (d - 1) : ℕ) : ℝ)
    capTie := false
  }
  have hM : ValidMarket M :=
    ⟨by omega, Nat.zero_lt_one, one_pos, fun _ => one_pos, fun i => by dsimp only [M]; exact Nat.cast_nonneg _⟩
  have hcard : (valueSet M).card = d := by
    have himg : valueSet M = (Finset.range d).image (fun k : ℕ => (k : ℝ)) := by
      ext x
      simp only [valueSet, M, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨min i.val (d - 1), by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, by omega⟩, by simp [min_eq_left (show k ≤ d - 1 by omega)]⟩
    rw [himg, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  refine ⟨M, 0, fun _ _ => 0, Fin.elim0, hM, hcard, ⟨fun _ => le_refl 0, fun t => Fin.elim0 t⟩, ?_⟩
  simp [totalDownCrossings, downCrossings]

lemma attainable_le_amgm {n d c : ℕ} (hd : 1 ≤ d) (h : IsAttainableDownCount n d c) :
    ((1 + c : ℕ) : ℝ) ≤ (1 + (n : ℝ) / (d : ℝ)) ^ d := by
  rcases h with ⟨M, L, states, movers, hM, hcard, hpath, rfl⟩
  have hC := (total_crossings_le M hM states movers hpath).1
  have hP := prod_one_add_le_amgm (valueSet M) (valueMult M) hcard hd (sum_valueMult_eq_n M)
  have h1 : ((1 + totalDownCrossings M states : ℕ) : ℝ) ≤ (totalProd M : ℝ) := by
    exact_mod_cast (show 1 + totalDownCrossings M states ≤ totalProd M by omega)
  exact le_trans h1 hP

/-- C7: Existence of the maximum `F(n, d)` and AM-GM upper bound `1 + F(n, d) ≤ (1 + n / d)^d`. -/
theorem maxDownwardCrossings_amgm_upper (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    IsAttainableDownCount n d (maxDownwardCrossings n d) ∧
    (∀ c : ℕ, IsAttainableDownCount n d c → c ≤ maxDownwardCrossings n d) ∧
    ((1 + maxDownwardCrossings n d : ℕ) : ℝ) ≤ (1 + (n : ℝ) / (d : ℝ)) ^ d := by
  let B : ℕ := Nat.floor ((1 + (n : ℝ) / (d : ℝ)) ^ d)
  have hbound : ∀ c : ℕ, IsAttainableDownCount n d c → c ≤ B := by
    intro c hc
    have hR := attainable_le_amgm hd hc
    have hcR : (c : ℝ) ≤ (1 + (n : ℝ) / (d : ℝ)) ^ d := by
      have : (c : ℝ) ≤ ((1 + c : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left c 1
      exact le_trans this hR
    exact Nat.le_floor hcR
  let Sfin : Finset ℕ := (Finset.range (B + 1)).filter fun c => IsAttainableDownCount n d c
  have h0_mem : 0 ∈ Sfin := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ B), attainable_zero n d hd hdn⟩
  let cmax := Sfin.max' ⟨0, h0_mem⟩
  have hcmax_mem := Finset.max'_mem Sfin ⟨0, h0_mem⟩
  have hcmax_att : IsAttainableDownCount n d cmax := (Finset.mem_filter.mp hcmax_mem).2
  have hcmax_ge : ∀ c : ℕ, IsAttainableDownCount n d c → c ≤ cmax := fun c hc =>
    Finset.le_max' Sfin c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound c hc)), hc⟩)
  have hsup_eq : maxDownwardCrossings n d = cmax := by
    unfold maxDownwardCrossings
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨0, attainable_zero n d hd hdn⟩ fun c hc => hcmax_ge c hc
    · exact le_csSup ⟨B, fun c hc => hbound c hc⟩ hcmax_att
  rw [hsup_eq]
  exact ⟨hcmax_att, hcmax_ge, attainable_le_amgm hd hcmax_att⟩

/-!
### Subgroup Splitting & Scaled Market Invariance for Section 6 (`C8`)
-/

/-- Given `val₀ : Fin n → ℕ` whose image has cardinality `r ≤ d ≤ n`, there exist integer
    offsets `off : Fin n → ℕ` with `∀ i, off i < n` such that `i ↦ (n + 1) * val₀ i + off i`
    takes exactly `d` distinct values. -/
lemma exists_split_offsets {n d : ℕ} (val₀ : Fin n → ℕ)
    (hr : (Finset.univ.image val₀).card ≤ d) (hdn : d ≤ n) :
    ∃ off : Fin n → ℕ, (∀ i : Fin n, off i < n) ∧
      (Finset.univ.image fun i : Fin n => (n + 1) * val₀ i + off i).card = d := by
  let r := (Finset.univ.image val₀).card
  suffices ∀ t : ℕ, r + t ≤ n →
      ∃ off : Fin n → ℕ, (∀ i : Fin n, off i ≤ t) ∧
        (Finset.univ.image fun i : Fin n => (n + 1) * val₀ i + off i).card = r + t by
    obtain ⟨off, hoff, hcard⟩ := this (d - r) (by omega)
    have hlt : ∀ i : Fin n, off i < n := by
      intro i
      by_cases hn0 : n = 0
      · subst hn0; exact Fin.elim0 i
      · have hr_pos : 1 ≤ r :=
          Finset.card_pos.mpr ⟨val₀ ⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have := hoff i
        omega
    refine ⟨off, hlt, ?_⟩
    rw [hcard]; omega
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun _ => le_refl 0, ?_⟩
    have hinj : Function.Injective (fun v : ℕ => (n + 1) * v) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h
    have himg : (Finset.univ.image fun i : Fin n => (n + 1) * val₀ i + 0) =
        (Finset.univ.image val₀).image (fun v => (n + 1) * v) := by
      ext x; simp
    rw [himg, Finset.card_image_of_injective _ hinj]; rfl
  | succ t ih =>
    intro hrt1
    obtain ⟨off, hoff, hcard⟩ := ih (by omega)
    let f : Fin n → ℕ := fun i => (n + 1) * val₀ i + off i
    have hlt_card : (Finset.univ.image f).card < (Finset.univ : Finset (Fin n)).card := by
      rw [hcard, Finset.card_fin]; omega
    obtain ⟨i₁, _, i₂, _, hne, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))
    let off' : Fin n → ℕ := Function.update off i₁ (t + 1)
    let f' : Fin n → ℕ := fun i => (n + 1) * val₀ i + off' i
    have hoff' : ∀ i : Fin n, off' i ≤ t + 1 := fun i => by
      by_cases hi : i = i₁
      · subst hi; simp [off']
      · simp [off', Function.update_of_ne hi]; exact Nat.le_succ_of_le (hoff i)
    have hnotmem : f' i₁ ∉ Finset.univ.image f := by
      rw [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      have hmod1 : f j % (n + 1) = off j := by
        have hlt_j : off j < n + 1 := by
          have := hoff j; omega
        simp [f, Nat.mod_eq_of_lt hlt_j]
      have hmod2 : f' i₁ % (n + 1) = t + 1 := by
        have hlt_t : t + 1 < n + 1 := by omega
        simp [f', off', Nat.mod_eq_of_lt hlt_t]
      have heq_mod : off j = t + 1 := by rw [← hmod1, hj, hmod2]
      have := hoff j; omega
    have himg' : Finset.univ.image f' = insert (f' i₁) (Finset.univ.image f) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = i₁
        · subst hj; exact Or.inl rfl
        · right; refine ⟨j, ?_⟩; simp [f, f', off', Function.update_of_ne hj]
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨i₁, rfl⟩
        · by_cases hj : j = i₁
          · subst hj; refine ⟨i₂, ?_⟩
            have h1 : f' i₂ = f i₂ := by simp [f, f', off', Function.update_of_ne hne.symm]
            rw [h1, ← hfeq]
          · refine ⟨j, ?_⟩; simp [f, f', off', Function.update_of_ne hj]
    refine ⟨off', hoff', ?_⟩
    change (Finset.univ.image f').card = r + (t + 1)
    rw [himg', Finset.card_insert_of_notMem hnotmem, hcard]
    ring

/-- Scaling weights by `s ≥ 1` and values to `s * val₀ i + off i` with `off i < s` preserves
    `ValidFlips` and every buyer's `flipDown` count whenever every visited weight stays
    strictly separated from every `val₀ i` (`activeWeight w₀ m ≠ val₀ i`). -/
lemma validFlips_scale_invariance {n : ℕ} {w₀ val₀ off : Fin n → ℕ} {s : ℕ} (hs : 1 ≤ s)
    (hoff : ∀ i : Fin n, off i < s) {i₁ i₂ : Fin n} (init : Fin n → Bool)
    (steps : List (Fin n × Bool))
    (hv : ValidFlips w₀ val₀ i₁ i₂ init steps)
    (hsep : FlipsAllMasks (fun m => ∀ q : Fin n, activeWeight w₀ m ≠ val₀ q) init steps) :
    let w₁ : Fin n → ℕ := fun i => s * w₀ i
    let val₁ : Fin n → ℕ := fun i => s * val₀ i + off i
    ValidFlips w₁ val₁ i₁ i₂ init steps ∧
    ∀ q : Fin n, flipDown w₁ (val₁ q) init steps = flipDown w₀ (val₀ q) init steps := by
  intro w₁ val₁
  have hW_scale : ∀ on : Fin n → Bool, activeWeight w₁ on = s * activeWeight w₀ on := fun on => by
    unfold activeWeight w₁
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hlt_iff : ∀ (W : ℕ) (q : Fin n), W ≠ val₀ q → (s * W < val₁ q ↔ W < val₀ q) := fun W q hne => by
    have hq := hoff q
    unfold val₁
    constructor <;> intro h
    · by_contra hge; push Not at hge
      have hgt : val₀ q + 1 ≤ W := by omega
      have : s * (val₀ q + 1) ≤ s * W := Nat.mul_le_mul_left s hgt
      have : s * (val₀ q + 1) = s * val₀ q + s := by ring
      omega
    · have : s * W + s ≤ s * val₀ q := by
        have := Nat.mul_le_mul_left s (show W + 1 ≤ val₀ q by omega)
        have hmul : s * (W + 1) = s * W + s := by ring
        omega
      omega
  have hgt_iff : ∀ (W : ℕ) (q : Fin n), W ≠ val₀ q → (val₁ q < s * W ↔ val₀ q < W) := fun W q hne => by
    have hq := hoff q
    unfold val₁
    constructor <;> intro h
    · by_contra hle; push Not at hle
      have : s * W ≤ s * val₀ q := Nat.mul_le_mul_left s hle
      omega
    · have h1 : s * (val₀ q + 1) ≤ s * W := Nat.mul_le_mul_left s h
      have h2 : s * (val₀ q + 1) = s * val₀ q + s := by ring
      omega
  induction steps generalizing init with
  | nil =>
    exact ⟨hv, fun _ => rfl⟩
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    rcases hv with ⟨h1, h2, hnp1, hnp2, hne, hact, hdec, hv_rest⟩
    rcases hsep with ⟨hsep0, hsep_rest⟩
    obtain ⟨hv1_rest, hdn_rest⟩ := ih (Function.update init i b) hv_rest hsep_rest
    have hsep1 : ∀ q : Fin n, activeWeight w₀ (Function.update init i b) ≠ val₀ q := by
      cases rest with
      | nil => exact hsep_rest
      | cons _ _ => exact hsep_rest.1
    refine ⟨⟨h1, h2, hnp1, hnp2, hne, ?_, ?_, hv1_rest⟩, fun q => ?_⟩
    · intro hb
      rw [hW_scale]
      have horig := hact hb
      have h1' : s * activeWeight w₀ init + w₁ i = s * (activeWeight w₀ init + w₀ i) := by
        unfold w₁; ring
      rw [h1']
      have hmul : s * (activeWeight w₀ init + w₀ i) + s ≤ s * val₀ i := by
        have := Nat.mul_le_mul_left s (show activeWeight w₀ init + w₀ i + 1 ≤ val₀ i by omega)
        have hmul2 : s * (activeWeight w₀ init + w₀ i + 1) = s * (activeWeight w₀ init + w₀ i) + s := by ring
        omega
      unfold val₁; omega
    · intro hb
      rw [hW_scale]
      exact (hgt_iff (activeWeight w₀ init) i (hsep0 i)).mpr (hdec hb)
    · simp only [flipDown, hW_scale, hdn_rest q]
      have hle_iff : s * activeWeight w₀ (Function.update init i b) ≤ val₁ q ↔
          activeWeight w₀ (Function.update init i b) ≤ val₀ q := by
        have hneq := hsep1 q
        have hgt := hgt_iff (activeWeight w₀ (Function.update init i b)) q hneq
        constructor <;> intro h <;> by_contra hc <;> push Not at hc
        · exact absurd (hgt.mpr hc) (not_lt_of_ge h)
        · exact absurd (hgt.mp hc) (not_lt_of_ge h)
      have hgt0 := hgt_iff (activeWeight w₀ init) q (hsep0 q)
      simp [hle_iff, hgt0]

/-- Elementary Bernoulli inequality `1 + 8 t ≤ (1 + t)^8` for `0 ≤ t`, giving
    `(1 / 8) * Real.log (1 + x) ≤ Real.log (1 + x / 8)` for `0 ≤ x`. -/
lemma log_one_add_div_eight {x : ℝ} (hx : 0 ≤ x) :
    (1 / 8 : ℝ) * Real.log (1 + x) ≤ Real.log (1 + x / 8) := by
  have h1 : 1 + x ≤ (1 + x / 8) ^ 8 := by
    have ht : 0 ≤ x / 8 := by linarith
    have hdiff : (1 + x / 8) ^ 8 - (1 + x) =
        (x / 8) ^ 2 * (28 + 56 * (x / 8) + 70 * (x / 8) ^ 2 + 56 * (x / 8) ^ 3 +
          28 * (x / 8) ^ 4 + 8 * (x / 8) ^ 5 + (x / 8) ^ 6) := by ring
    have hnn : 0 ≤ (1 + x / 8) ^ 8 - (1 + x) := by rw [hdiff]; positivity
    linarith
  have hlog : Real.log (1 + x) ≤ Real.log ((1 + x / 8) ^ 8) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- C8: Integer-market lower bound for `F(n, d)`, uniform logarithmic order
    `log(1 + F(n, d)) = Θ(d log(1 + n / d))` for all `n ≥ 8`, `1 ≤ d ≤ n`, and fixed-`d`
    polynomial order `F(n, d) = Θ_d(n^d)` for all `n ≥ 8 d`. -/
theorem maxDownwardCrossings_asymptotic_lower (n d : ℕ) (hn : 8 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) :
    let r : ℕ := min d (n / 4)
    let k : ℕ := n / (4 * r)
    (∃ (M : Market n) (L : ℕ) (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n),
      ValidMarket M ∧ IsUnitTickIntMarket M ∧ (valueSet M).card = d ∧
      IsImprovePath M states movers ∧ UsesTwoIntBids states ∧ NoTiesOnPath M states ∧
      (1 + k) ^ r ≤ 1 + totalDownCrossings M states) ∧
    (1 + k) ^ r ≤ 1 + maxDownwardCrossings n d ∧
    (d : ℝ) / 64 * Real.log (1 + (n : ℝ) / (d : ℝ)) ≤
      Real.log (1 + (maxDownwardCrossings n d : ℝ)) ∧
    Real.log (1 + (maxDownwardCrossings n d : ℝ)) ≤
      (d : ℝ) * Real.log (1 + (n : ℝ) / (d : ℝ)) ∧
    (8 * d ≤ n →
      ((n : ℝ) / (8 * (d : ℝ))) ^ d ≤ 1 + (maxDownwardCrossings n d : ℝ) ∧
      1 + (maxDownwardCrossings n d : ℝ) ≤ (2 * (n : ℝ) / (d : ℝ)) ^ d) := by
  intro r k
  have hr_ge1 : 1 ≤ r := le_min hd (by omega)
  have hr_le_d : r ≤ d := min_le_left _ _
  have hr_le_n4 : r ≤ n / 4 := min_le_right _ _
  have h4r_le_n : 4 * r ≤ n := by omega
  have hk_ge1 : 1 ≤ k := Nat.div_pos h4r_le_n (by omega)
  have h4kr_le_n : 4 * k * r ≤ n := by
    calc 4 * k * r = k * (4 * r) := by ring
      _ ≤ n := Nat.div_mul_le_self n (4 * r)
  let d' : ℕ := r - 1
  have hr_eq : r = d' + 1 := by omega
  let counts : Fin d' → ℕ := fun _ => k
  have hcounts : ∀ j : Fin d', 1 ≤ counts j := fun _ => hk_ge1
  let b : ℕ := n - 3 - 2 * k * d'
  have hb_ge1 : 1 ≤ b := by
    by_cases hd'0 : d' = 0
    · simp only [b, hd'0, mul_zero, Nat.sub_zero]; omega
    · have hd'1 : 1 ≤ d' := Nat.pos_of_ne_zero hd'0
      have hmul : 2 * k * d' + 4 ≤ 4 * k * r := by
        rw [hr_eq]; nlinarith
      omega
  have htot_eq : totBuyers d' counts b = n := by
    unfold totBuyers lowCount
    rw [totalPairs_eq_sum]
    have hsum : ∑ _j : Fin d', k = d' * k := by simp
    change b + 3 + (∑ _j : Fin d', k) + (∑ _j : Fin d', k) = n
    rw [hsum]
    have hmul : 2 * k * d' + 3 < n := by
      by_cases hd'0 : d' = 0
      · simp only [hd'0, mul_zero, zero_add]; omega
      · have hd'1 : 1 ≤ d' := Nat.pos_of_ne_zero hd'0
        rw [hr_eq] at h4kr_le_n; nlinarith
    have hcomm : d' * k + d' * k = 2 * k * d' := by ring
    omega
  -- Construct the scaled d-distinct-value witness on Fin (totBuyers d' counts b), then transport via htot_eq.
  have hex_witness :
      ∃ (M : Market n) (L : ℕ) (states : Fin (L + 1) → Fin n → ℝ) (movers : Fin L → Fin n),
        ValidMarket M ∧ IsUnitTickIntMarket M ∧ (valueSet M).card = d ∧
        IsImprovePath M states movers ∧ UsesTwoIntBids states ∧ NoTiesOnPath M states ∧
        (1 + k) ^ r ≤ 1 + totalDownCrossings M states := by
    suffices ∀ m : ℕ, totBuyers d' counts b = m → 8 ≤ m → r ≤ d → d ≤ m →
        ∃ (M : Market m) (L : ℕ) (states : Fin (L + 1) → Fin m → ℝ) (movers : Fin L → Fin m),
          ValidMarket M ∧ IsUnitTickIntMarket M ∧ (valueSet M).card = d ∧
          IsImprovePath M states movers ∧ UsesTwoIntBids states ∧ NoTiesOnPath M states ∧
          (1 + k) ^ r ≤ 1 + totalDownCrossings M states by
      exact this n htot_eq hn hr_le_d hdn
    intro m hm hm8 hrd hdm
    subst hm
    let w₀ := buyerWeight d' counts b
    let val₀ := buyerValNat d' counts b
    let M₀ := weightMarket w₀ val₀ false
    obtain ⟨hst0, hval_set0, hm0, hmj0, htierP0⟩ := sharpMarket_value_facts d' counts b hcounts hb_ge1 false
    obtain ⟨hv0, hup0, hdn0, _, _, hsep0⟩ := fullSharpSteps_spec d' counts b hb_ge1
    -- Cardinality of image of val₀ is d' + 1 = r.
    have hcard0 : (Finset.univ.image val₀).card = r := by
      have himg : (Finset.univ.image (fun i : Fin (totBuyers d' counts b) => (val₀ i : ℝ))) = valueSet M₀ := rfl
      have h1 : (Finset.univ.image val₀).card = (valueSet M₀).card := by
        rw [← himg]
        have hcomp : Finset.univ.image (fun i : Fin (totBuyers d' counts b) => (val₀ i : ℝ)) =
            (Finset.univ.image val₀).image (fun x : ℕ => (x : ℝ)) := by ext x; simp
        rw [hcomp, Finset.card_image_of_injective _ Nat.cast_injective]
      rw [h1, hval_set0, Finset.card_image_of_injective _ hst0.injective, Finset.card_fin, hr_eq]
    -- Choose offsets splitting val₀ into exactly d distinct values!
    obtain ⟨off, hoff_lt, hcard1⟩ := exists_split_offsets val₀ (by omega) hdm
    let s := totBuyers d' counts b + 1
    let w₁ : Fin (totBuyers d' counts b) → ℕ := fun i => s * w₀ i
    let val₁ : Fin (totBuyers d' counts b) → ℕ := fun i => s * val₀ i + off i
    have hoff_s : ∀ i, off i < s := fun i => lt_trans (hoff_lt i) (Nat.lt_succ_self _)
    have hsep_buyers : FlipsAllMasks (fun mask => ∀ q, activeWeight w₀ mask ≠ val₀ q)
        (initMask d' counts b) (fullSharpSteps d' counts b) := by
      have hmono : ∀ (on : Fin (totBuyers d' counts b) → Bool) (l : List (Fin (totBuyers d' counts b) × Bool)),
          FlipsAllMasks (fun mask => ∀ i ≤ d', activeWeight w₀ mask ≠ tierValNat d' counts b i) on l →
          FlipsAllMasks (fun mask => ∀ q, activeWeight w₀ mask ≠ val₀ q) on l := by
        intro on l
        induction l generalizing on with
        | nil =>
          intro h q
          unfold val₀ buyerValNat
          split_ifs with hlt
          · exact h 0 (Nat.zero_le d')
          · have hp : q.val - lowCount d' counts b < totalPairs d' counts := by
              have := q.isLt; unfold totBuyers at this; omega
            exact h (pairTier d' counts (q.val - lowCount d' counts b) + 1)
              (Nat.succ_le_of_lt (pairTier_spec d' counts hp).1)
        | cons p rest ih =>
          rcases p with ⟨idx, fl⟩
          intro ⟨h0, hrest⟩
          refine ⟨fun q => ?_, ih _ hrest⟩
          unfold val₀ buyerValNat
          split_ifs with hlt
          · exact h0 0 (Nat.zero_le d')
          · have hp : q.val - lowCount d' counts b < totalPairs d' counts := by
              have := q.isLt; unfold totBuyers at this; omega
            exact h0 (pairTier d' counts (q.val - lowCount d' counts b) + 1)
              (Nat.succ_le_of_lt (pairTier_spec d' counts hp).1)
      exact hmono _ _ hsep0
    obtain ⟨hv1, hdn_same⟩ := validFlips_scale_invariance (Nat.succ_pos _) hoff_s
      (initMask d' counts b) (fullSharpSteps d' counts b) hv0 hsep_buyers
    have hw1_pos : ∀ i, 1 ≤ w₁ i := fun i => Nat.mul_pos (Nat.succ_pos _) (buyerWeight_pos d' counts b i)
    have hne_perm : perm0Idx d' counts b ≠ perm1Idx d' counts b := by
      intro h; simp [perm0Idx, perm1Idx, Fin.ext_iff] at h
    let M₁ := weightMarket w₁ val₁ false
    obtain ⟨states, movers, hpath1, htwo1, hnotie1, _, hdn1_s, _⟩ :=
      validFlips_to_improvePath (by omega) hw1_pos val₁ false hne_perm
        (initMask d' counts b) (fullSharpSteps d' counts b) hv1
    have hcard_M1 : (valueSet M₁).card = d := by
      have himg : valueSet M₁ = (Finset.univ.image val₁).image (fun x : ℕ => (x : ℝ)) := by
        ext x; simp [valueSet, M₁, weightMarket]
      rw [himg, Finset.card_image_of_injective _ Nat.cast_injective]
      exact hcard1
    -- Show 1 + totalDownCrossings M₁ states = totalProd M₀ ≥ (1 + k)^r!
    have hC_eq : totalDownCrossings M₁ states + 1 = totalProd M₀ := by
      have hsum_same : totalDownCrossings M₁ states =
          ∑ q : Fin (totBuyers d' counts b), flipDown w₀ (val₀ q) (initMask d' counts b) (fullSharpSteps d' counts b) := by
        unfold totalDownCrossings
        refine Finset.sum_congr rfl fun q _ => ?_
        have hvq : M₁.value q = (val₁ q : ℝ) := rfl
        rw [hvq, hdn1_s (val₁ q), hdn_same q]
      -- Compute ∑ q, flipDown w₀ (val₀ q) = totalProd M₀ - 1 using M₀!
      obtain ⟨states₀, _, _, _, _, _, hdn0_s, _⟩ :=
        validFlips_to_improvePath (by omega) (buyerWeight_pos d' counts b) val₀ false hne_perm
          (initMask d' counts b) (fullSharpSteps d' counts b) hv0
      have hper0 : ∀ v ∈ valueSet M₀, downCrossings M₀ states₀ v = tierProd M₀ v := by
        intro v hv_mem
        rw [hval_set0, Finset.mem_image] at hv_mem
        obtain ⟨idx, _, rfl⟩ := hv_mem
        rw [htierP0 idx]
        simpa using (hdn0_s (tierValNat d' counts b idx.val)).trans (hdn0 idx.val (Nat.le_of_lt_succ idx.isLt))
      have hgroup0 : ∑ q : Fin (totBuyers d' counts b), downCrossings M₀ states₀ (M₀.value q) =
          ∑ v ∈ valueSet M₀, valueMult M₀ v * downCrossings M₀ states₀ v := by
        have h1 : ∑ q : Fin (totBuyers d' counts b), downCrossings M₀ states₀ (M₀.value q) =
            ∑ v ∈ valueSet M₀, ∑ q ∈ Finset.univ.filter (fun q => M₀.value q = v), downCrossings M₀ states₀ (M₀.value q) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext q; simp [valueSet]
          · intro v₁ _ v₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro q h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        rw [h1]
        refine Finset.sum_congr rfl fun v _ => ?_
        calc ∑ q ∈ Finset.univ.filter (fun q => M₀.value q = v), downCrossings M₀ states₀ (M₀.value q)
            = ∑ _q ∈ Finset.univ.filter (fun q => M₀.value q = v), downCrossings M₀ states₀ v :=
              Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
          _ = valueMult M₀ v * downCrossings M₀ states₀ v := by simp [valueMult]
      have hsum0 : ∑ q : Fin (totBuyers d' counts b), flipDown w₀ (val₀ q) (initMask d' counts b) (fullSharpSteps d' counts b) =
          ∑ q : Fin (totBuyers d' counts b), downCrossings M₀ states₀ (M₀.value q) := by
        refine Finset.sum_congr rfl fun q _ => (hdn0_s (val₀ q)).symm
      rw [hsum_same, hsum0, hgroup0, totalProd_eq_one_add_sum M₀]
      have hcongr : ∑ v ∈ valueSet M₀, valueMult M₀ v * downCrossings M₀ states₀ v =
          ∑ v ∈ valueSet M₀, valueMult M₀ v * tierProd M₀ v :=
        Finset.sum_congr rfl fun v hv => by rw [hper0 v hv]
      rw [hcongr]; ring
    have hP0_ge : (1 + k) ^ r ≤ totalProd M₀ := by
      unfold totalProd
      rw [hval_set0, Finset.prod_image (fun a _ b _ h => hst0.injective h), Fin.prod_univ_succ, hm0]
      have hprod_succ : ∏ j : Fin d', (1 + valueMult M₀ ((fun x : Fin (d' + 1) => (tierValNat d' counts b x.val : ℝ)) j.succ)) =
          (1 + k) ^ d' := by
        calc _ = ∏ _j : Fin d', (1 + k) := Finset.prod_congr rfl fun j _ => by rw [hmj0 j]
          _ = (1 + k) ^ d' := by simp
      rw [hprod_succ, hr_eq, pow_succ']
      refine Nat.mul_le_mul_right _ ?_
      have hlow_ge_k : k ≤ lowCount d' counts b := by
        have h1 : lowCount d' counts b = totBuyers d' counts b - totalPairs d' counts := by
          unfold totBuyers; omega
        have htp : totalPairs d' counts = d' * k := by rw [totalPairs_eq_sum]; simp [counts]
        rw [h1, htp]
        have h4kr' : 4 * k * r ≤ totBuyers d' counts b := by
          have : totBuyers d' counts b = n := htot_eq; omega
        rw [hr_eq] at h4kr'
        have hsum_le : d' * k + k ≤ totBuyers d' counts b := by nlinarith
        omega
      omega
    refine ⟨M₁, (fullSharpSteps d' counts b).length, states, movers,
      weightMarket_valid (by omega) w₁ hw1_pos val₁ false,
      weightMarket_isUnitTickInt w₁ val₁ false,
      hcard_M1, hpath1, htwo1, hnotie1, by omega⟩
  obtain ⟨M, L, states, movers, hM, hInt, hcard, hpath, htwo, hnotie, hC_ge⟩ := hex_witness
  have hF_ge : (1 + k) ^ r ≤ 1 + maxDownwardCrossings n d := by
    have hle := (maxDownwardCrossings_amgm_upper n d hd hdn).2.1
      (totalDownCrossings M states) ⟨M, L, states, movers, hM, hcard, hpath, rfl⟩
    omega
  -- Real-number asymptotic inequalities!
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hr_ge_d8 : (d : ℝ) / 8 ≤ (r : ℝ) := by
    by_cases hle : d ≤ n / 4
    · have : r = d := min_eq_left hle
      rw [this]; linarith
    · have : r = n / 4 := min_eq_right (le_of_not_ge hle)
      rw [this]
      have hnat : n ≤ 8 * (n / 4) := by omega
      have hdR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
      have hR : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
  have hk_ge_n8d : (n : ℝ) / (8 * (d : ℝ)) ≤ (k : ℝ) := by
    by_cases hle : d ≤ n / 4
    · have hr_d : r = d := min_eq_left hle
      have h4d_le : 4 * d ≤ n := by omega
      have hnat : n ≤ 8 * d * k := by
        have hrem : n < (n / (4 * d) + 1) * (4 * d) := by
          have := Nat.lt_div_mul_add (show 0 < 4 * d by omega) (a := n)
          linarith [Nat.add_mul (n / (4 * d)) 1 (4 * d)]
        have hk_eq : k = n / (4 * d) := by simp [k, hr_d]
        have hk1 : 1 ≤ n / (4 * d) := Nat.div_pos h4d_le (by omega)
        rw [hk_eq]; nlinarith
      have hR : (n : ℝ) ≤ 8 * (d : ℝ) * (k : ℝ) := by exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have hn_lt : n < 4 * d := by omega
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
      have hnd : (n : ℝ) / (8 * (d : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (n : ℝ) < 4 * (d : ℝ) := by exact_mod_cast hn_lt
        linarith
      linarith
  have hlog_up : Real.log (1 + (maxDownwardCrossings n d : ℝ)) ≤ (d : ℝ) * Real.log (1 + (n : ℝ) / (d : ℝ)) := by
    have hamgm := (maxDownwardCrossings_amgm_upper n d hd hdn).2.2
    have hcast : ((1 + maxDownwardCrossings n d : ℕ) : ℝ) = 1 + (maxDownwardCrossings n d : ℝ) := by
      push_cast; rfl
    rw [hcast] at hamgm
    have h1 := Real.log_le_log (by positivity) hamgm
    rw [Real.log_pow] at h1
    exact h1
  have hlog_lo : (d : ℝ) / 64 * Real.log (1 + (n : ℝ) / (d : ℝ)) ≤
      Real.log (1 + (maxDownwardCrossings n d : ℝ)) := by
    have hF_geR : ((1 + (k : ℝ)) ^ r) ≤ 1 + (maxDownwardCrossings n d : ℝ) := by
      have : (((1 + k) ^ r : ℕ) : ℝ) ≤ ((1 + maxDownwardCrossings n d : ℕ) : ℝ) := by
        exact_mod_cast hF_ge
      push_cast at this; exact this
    have h1 : (r : ℝ) * Real.log (1 + (k : ℝ)) ≤ Real.log (1 + (maxDownwardCrossings n d : ℝ)) := by
      have h := Real.log_le_log (by positivity) hF_geR
      rw [Real.log_pow] at h
      exact h
    have h2 : Real.log (1 + ((n : ℝ) / (d : ℝ)) / 8) ≤ Real.log (1 + (k : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      have heq : ((n : ℝ) / (d : ℝ)) / 8 = (n : ℝ) / (8 * (d : ℝ)) := by ring
      rw [heq]; linarith
    have h3 := log_one_add_div_eight (div_nonneg (Nat.cast_nonneg n) (le_of_lt hd_pos))
    have hnd_nn : 0 ≤ (n : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg n) (le_of_lt hd_pos)
    have hlog_nn : 0 ≤ Real.log (1 + (n : ℝ) / (d : ℝ)) := Real.log_nonneg (by linarith)
    calc (d : ℝ) / 64 * Real.log (1 + (n : ℝ) / (d : ℝ))
        = ((d : ℝ) / 8) * ((1 / 8 : ℝ) * Real.log (1 + (n : ℝ) / (d : ℝ))) := by ring
      _ ≤ (r : ℝ) * ((1 / 8 : ℝ) * Real.log (1 + (n : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hr_ge_d8 (by positivity)
      _ ≤ (r : ℝ) * Real.log (1 + (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans h3 h2) (Nat.cast_nonneg r)
      _ ≤ Real.log (1 + (maxDownwardCrossings n d : ℝ)) := h1
  have hpoly : 8 * d ≤ n →
      ((n : ℝ) / (8 * (d : ℝ))) ^ d ≤ 1 + (maxDownwardCrossings n d : ℝ) ∧
      1 + (maxDownwardCrossings n d : ℝ) ≤ (2 * (n : ℝ) / (d : ℝ)) ^ d := by
    intro h8d
    have hr_d : r = d := min_eq_left (by omega)
    constructor
    · have hF_geR : ((1 + (k : ℝ)) ^ d) ≤ 1 + (maxDownwardCrossings n d : ℝ) := by
        rw [hr_d] at hF_ge
        have : (((1 + k) ^ d : ℕ) : ℝ) ≤ ((1 + maxDownwardCrossings n d : ℕ) : ℝ) := by
          exact_mod_cast hF_ge
        push_cast at this; exact this
      calc ((n : ℝ) / (8 * (d : ℝ))) ^ d
          ≤ (1 + (k : ℝ)) ^ d :=
            pow_le_pow_left₀ (by positivity) (by linarith) d
        _ ≤ 1 + (maxDownwardCrossings n d : ℝ) := hF_geR
    · have hamgm := (maxDownwardCrossings_amgm_upper n d hd hdn).2.2
      have hcast : ((1 + maxDownwardCrossings n d : ℕ) : ℝ) = 1 + (maxDownwardCrossings n d : ℝ) := by
        push_cast; rfl
      rw [hcast] at hamgm
      have h1nd : 1 + (n : ℝ) / (d : ℝ) ≤ 2 * (n : ℝ) / (d : ℝ) := by
        have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        have h1le : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hdnR
        have h2 : 2 * (n : ℝ) / (d : ℝ) = 2 * ((n : ℝ) / (d : ℝ)) := by ring
        linarith
      exact le_trans hamgm (pow_le_pow_left₀ (by positivity) h1nd d)
  exact ⟨⟨M, L, states, movers, hM, hInt, hcard, hpath, htwo, hnotie, hC_ge⟩,
    hF_ge, hlog_lo, hlog_up, hpoly⟩

end WalrasianAllOrNothing

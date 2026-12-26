/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountReferenceMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A lower bound on the stability density normalizer -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- The reference region for the lower bound at the balanced rate \(\sqrt n\). -/
def normalizerRegion (n : ℕ) : Set (AssignedVector n) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) (1 / 2)) ∧
    |(∑ i, x i) - Real.sqrt n| ≤ 16 ∧ (∑ i, x i ^ 2) ≤ 16}

theorem measurableSet_normalizerRegion (n : ℕ) : MeasurableSet (normalizerRegion n) := by
  unfold normalizerRegion
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  have h (i : Fin n) : MeasurableSet {x : AssignedVector n | x i ∈ Icc (0 : ℝ) (1 / 2)} :=
    measurableSet_Icc.preimage (measurable_pi_apply i)
  exact (MeasurableSet.iInter h).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))

private theorem eventually_reference_max_half_sqrt :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-(Real.sqrt n / 2)) ≤ 1 / 4 := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ Real.sqrt n / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hsqrt.eventually_ge_atTop (2 * b)] with n hn
    linarith
  have hs := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul (4 : ℝ)
  have ht' : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(Real.sqrt n / 2))) atTop (𝓝 0) := by
    rw [mul_zero] at hs
    apply hs.congr
    intro n
    simp only [Function.comp_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  exact ht'.eventually_le_const (by norm_num)

theorem referenceVector_nonneg_ae (n : ℕ) :
    ∀ᵐ z ∂referenceVector n, ∀ i, 0 ≤ z i := by
  rw [ae_all_iff]
  intro i
  have hp : MeasurePreserving (Function.eval i) (referenceVector n) (expMeasure 1) := by
    let := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
    exact measurePreserving_eval _ _
  exact hp.quasiMeasurePreserving.ae (ae_pos_expMeasure_one.mono fun _ h ↦ h.le)

theorem eventually_rescaledReference_normalizerRegion :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ≥0∞) ≤
      rescaledReference n (Real.sqrt n) (normalizerRegion n) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_reference_max_half_sqrt] with n hn htail
  let r := Real.sqrt (n : ℝ)
  have hnNat : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hr : 0 < r := Real.sqrt_pos.mpr hnR
  have hrn : r ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  let sc : AssignedVector n → AssignedVector n := fun v i ↦ r⁻¹ * v i
  let S := sc ⁻¹' normalizerRegion n
  have hsc : Measurable sc := by unfold sc; fun_prop
  have hS : MeasurableSet S := (measurableSet_normalizerRegion n).preimage hsc
  change (1 / 2 : ℝ≥0∞) ≤ ((referenceVector n).map sc) (normalizerRegion n)
  rw [Measure.map_apply hsc (measurableSet_normalizerRegion n)]
  change (1 / 2 : ℝ≥0∞) ≤ referenceVector n S
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by norm_num [ENNReal.ofReal_div_of_pos],
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hcompl : (referenceVector n).real Sᶜ = 1 - (referenceVector n).real S := by
    rw [measureReal_compl hS, probReal_univ]
  let A := {v : AssignedVector n | ∃ i, r / 2 < v i}
  let B := {v : AssignedVector n | 16 * r ≤ |(∑ i, v i) - n|}
  let D := {v : AssignedVector n | 16 * (n : ℝ) ≤ ∑ i, v i ^ 2}
  have hA : (referenceVector n).real A ≤ 1 / 4 :=
    (referenceVector_real_exists_gt_le n (by positivity)).trans htail
  have hB : (referenceVector n).real B ≤ 1 / 256 := by
    have he : (n : ℝ) / (16 * r) ^ 2 = 1 / 256 := by
      rw [mul_pow, hrn]
      field_simp
      norm_num
    have h := referenceVector_sum_deviation n (show 0 < 16 * r by positivity)
    rw [he] at h
    change (referenceVector n B).toReal ≤ _
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hD : (referenceVector n).real D ≤ 1 / 8 := by
    have h := referenceVector_square_sum_tail hnNat (show (0 : ℝ) < 16 by norm_num)
    norm_num at h ⊢
    exact h
  have hpre : ∀ᵐ v ∂referenceVector n, v ∈ Sᶜ → v ∈ A ∪ (B ∪ D) := by
    filter_upwards [referenceVector_nonneg_ae n] with v hv hbad
    by_contra h
    have hnA : ∀ i, v i ≤ r / 2 := by
      intro i
      exact le_of_not_gt fun hi ↦ h (Or.inl ⟨i, hi⟩)
    have hnB : |(∑ i, v i) - n| < 16 * r := lt_of_not_ge fun hb ↦ h (Or.inr (Or.inl hb))
    have hnD : (∑ i, v i ^ 2) < 16 * (n : ℝ) := lt_of_not_ge fun hd ↦ h (Or.inr (Or.inr hd))
    apply hbad
    change sc v ∈ normalizerRegion n
    refine ⟨fun i ↦ ⟨mul_nonneg (inv_nonneg.mpr hr.le) (hv i), ?_⟩, ?_, ?_⟩
    · change r⁻¹ * v i ≤ 1 / 2
      rw [← div_eq_inv_mul, div_le_iff₀ hr]
      linarith [hnA i]
    · change |(∑ i, r⁻¹ * v i) - r| ≤ 16
      rw [← Finset.mul_sum, ← div_eq_inv_mul, div_sub' hr.ne']
      rw [show r * r = (n : ℝ) by simpa only [sq] using hrn, abs_div, abs_of_pos hr,
        div_le_iff₀ hr]
      exact hnB.le
    · change (∑ i, (r⁻¹ * v i) ^ 2) ≤ 16
      simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, hrn, ← div_eq_inv_mul]
      exact (div_le_iff₀ hnR).mpr hnD.le
  have hm : (referenceVector n).real Sᶜ ≤ (referenceVector n).real (A ∪ (B ∪ D)) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hpre)
  have hu := (measureReal_union_le (μ := referenceVector n) A (B ∪ D)).trans
    (add_le_add hA ((measureReal_union_le B D).trans (add_le_add hB hD)))
  linarith [hm.trans hu, hcompl]

end MarketFirstBridge.StableCountSeparation

/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountExponentialTail
public import MarketFirstBridge.StableCountChernoff
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Bounded empirical means for the exponential reference arrays -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Each empirical mean of a bounded function has an exponential two-sided deviation bound. -/
theorem measureReal_product_mean_deviation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {h : ℝ}
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ μ).real
      {v | h < |(∑ i, f (v i)) / n - ∫ x, f x ∂μ|} ≤
        2 * Real.exp (-(n : ℝ) * h ^ 2 / 4) := by
  let ν : Measure (Fin n → Ω) := Measure.pi fun _ ↦ μ
  let m := ∫ x, f x ∂μ
  let X (i : Fin n) (v : Fin n → Ω) := f (v i)
  have hi : iIndepFun X ν :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ f) (fun _ ↦ hf)
  have hm (i : Fin n) : Measurable (X i) := hf.comp (measurable_pi_apply i)
  have hb' (i : Fin n) (v : Fin n → Ω) : X i v ∈ Icc (0 : ℝ) 1 := hb _
  have he (i : Fin n) : (∫ v, X i v ∂ν) = m := by
    have hmap := integral_map (μ := ν) (measurable_pi_apply i).aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq] at hmap
    exact hmap.symm
  have hmean : (∑ i, ∫ v, X i v ∂ν) = (n : ℝ) * m := by
    simp [he, nsmul_eq_mul]
  have hmp : m ≤ 1 := by
    exact (integral_mono_of_nonneg (ae_of_all _ fun x ↦ (hb x).1) (integrable_const 1)
      (ae_of_all _ fun x ↦ (hb x).2)).trans_eq (by simp)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdn : (n : ℝ) * h ≤ 2 * n := by nlinarith
  have hmean' : (∑ i, ∫ v, X i v ∂ν) ≤ n := by
    rw [hmean]
    exact mul_le_of_le_one_right hn'.le hmp
  have hu := measureReal_sum_ge_mean_add hi hm hb' hn' hmean' (mul_nonneg hn'.le h₀) hdn
  have hl := measureReal_sum_le_mean_sub hi hm hb' hn' hmean' (mul_nonneg hn'.le h₀) hdn
  have hexp : (((n : ℝ) * h) ^ 2 / (4 * n)) = (n : ℝ) * h ^ 2 / 4 := by field_simp
  rw [hmean, hexp] at hu hl
  let U := {v | (n : ℝ) * m + n * h ≤ ∑ i, X i v}
  let L := {v | (∑ i, X i v) ≤ (n : ℝ) * m - n * h}
  have hcov : {v | h < |(∑ i, X i v) / n - m|} ⊆ U ∪ L := by
    intro v hv
    change h < |(∑ i, X i v) / n - m| at hv
    rcases lt_abs.mp hv with hv | hv
    · left
      change (n : ℝ) * m + n * h ≤ ∑ i, X i v
      have hh : m + h < (∑ i, X i v) / n := by linarith
      nlinarith [(lt_div_iff₀ hn').mp hh]
    · right
      change (∑ i, X i v) ≤ (n : ℝ) * m - n * h
      have hh : (∑ i, X i v) / n < m - h := by linarith
      nlinarith [(div_lt_iff₀ hn').mp hh]
  change ν.real {v | h < |(∑ i, X i v) / n - m|} ≤ _
  have hbound := (measureReal_mono (μ := ν) hcov).trans (measureReal_union_le U L)
  have he' : -((n : ℝ) * h ^ 2 / 4) = -(n : ℝ) * h ^ 2 / 4 := by ring
  rw [he'] at hu hl
  linarith [hbound.trans (add_le_add hu hl)]

/-- An exponential score clipped to the unit interval. -/
noncomputable def clippedScore (x : ℝ) : ℝ := min (max 0 x) 1

theorem measurable_clippedScore : Measurable clippedScore := by unfold clippedScore; fun_prop

theorem clippedScore_mem_Icc (x : ℝ) : clippedScore x ∈ Icc 0 1 :=
  ⟨le_min (le_max_left _ _) zero_le_one, min_le_right _ _⟩

theorem integral_clippedScore :
    ∫ x, clippedScore x ∂expMeasure 1 = 1 - Real.exp (-1) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hf : Integrable clippedScore (expMeasure 1) :=
    (memLp_top_of_bound measurable_clippedScore.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_of_nonneg (clippedScore_mem_Icc x).1]
        using (clippedScore_mem_Icc x).2)).integrable (by simp)
  rw [hf.integral_eq_integral_meas_lt (ae_of_all _ fun x ↦ (clippedScore_mem_Icc x).1)]
  have ht (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (expMeasure 1).real {x | t < clippedScore x} =
        (Iio (1 : ℝ)).indicator (fun s ↦ Real.exp (-s)) t := by
    change 0 < t at ht
    by_cases ht' : t < 1
    · rw [indicator_of_mem (show t ∈ Iio (1 : ℝ) from ht')]
      have he : {x | t < clippedScore x} = Ioi t := by
        ext x
        simp [clippedScore, ht', not_lt_of_ge ht.le]
      rw [he, expMeasure_one_real_Ioi ht.le]
    · have he : {x | t < clippedScore x} = ∅ := by
        ext x
        simp [not_lt_of_ge ((clippedScore_mem_Icc x).2.trans (le_of_not_gt ht'))]
      rw [he, measureReal_empty, indicator_of_notMem (show t ∉ Iio (1 : ℝ) from ht')]
  rw [setIntegral_congr_fun measurableSet_Ioi ht, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm]
  change (∫ x in Ioo 0 1, Real.exp (-x)) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_neg (f := Real.exp) (a := (0 : ℝ)) (b := 1)
  rw [h, integral_exp]
  simp

end MarketFirstBridge.StableCountSeparation

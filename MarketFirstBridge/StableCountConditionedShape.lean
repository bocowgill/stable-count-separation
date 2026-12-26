/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountAssignedDensity
public import MarketFirstBridge.StableCountNormalizer

/-! # A polynomial comparison for the assigned marks under diagonal stability -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour Filter
open scoped ENNReal

/-- The unnormalized stability mass on a measurable subset of assigned marks. -/
noncomputable def kernelMass (n : ℕ) (C : Set (AssignedPair n)) : ℝ≥0∞ :=
  ∫⁻ z in C, ENNReal.ofReal (stabilityKernel z.1 z.2)
    ∂(assignedVolume n).prod (assignedVolume n)

/-- Lower bound on the diagonal stability normalizer, uniform whenever the discount is at
least one half. -/
theorem eventually_kernelMass_lower :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 1 / 2 ≤ a →
      ENNReal.ofReal (Real.exp ((n : ℝ) - 768) / (n : ℝ) ^ n) * (1 / 2 * (1 / 2 : ℝ≥0∞)) ≤
        kernelMass n (assignedCube n a ×ˢ assignedCube n a) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_rescaledReference_normalizerRegion]
    with n hn hmass a ha
  let r := Real.sqrt (n : ℝ)
  let C := normalizerRegion n
  have hC : MeasurableSet (C ×ˢ C) := (measurableSet_normalizerRegion n).prod
    (measurableSet_normalizerRegion n)
  have hr : 0 < r := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < n by omega)
  have hrn : r ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsub : C ⊆ assignedCube n a := by
    intro x hx i _
    exact ⟨(hx.1 i).1, (hx.1 i).2.trans ha⟩
  have h := rescaledReference_le_weightedVolume hr hrn
    (show 0 ≤ (16 : ℝ) by norm_num) (show 0 ≤ (16 : ℝ) by norm_num) hC
    (fun z hz ↦ ⟨fun i ↦ (hz.1.1 i).1, fun i ↦ (hz.2.1 i).1, fun i j ↦ by
      have hp := mul_le_mul (hz.1.1 i).2 (hz.2.1 j).2 (hz.2.1 j).1 (by norm_num)
      linarith⟩)
    (fun z hz ↦ ⟨hz.1.2.1, hz.2.2.1⟩)
    (fun z hz ↦ ⟨hz.1.2.2, hz.2.2.2⟩)
  rw [Measure.prod_prod] at h
  norm_num at h
  rw [show (n : ℝ) - 256 - 512 = n - 768 by ring] at h
  refine ((mul_le_mul_right (a := ENNReal.ofReal _)
    (mul_le_mul hmass hmass bot_le bot_le)).trans h).trans ?_
  exact lintegral_mono_set (Set.prod_mono hsub hsub)

/-- Conditional on diagonal stability, a bad assigned-shape event has probability at most
a polynomial factor times the reference probability. This version is cross-multiplied. -/
theorem eventually_stable_assigned_shape_le :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 1 / 2 ≤ a → a < 1 →
      ∀ H : Set (ℝ × AssignedPair n), MeasurableSet H →
        marksProfileMeasure n n
          {p | assignedShape (discountedAssigned a (assignedCells (diagonal n) p)) ∈ H ∧
            p ∈ stableMarkEvent n a} ≤
          (↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.exp (768 + 17 / 8)) *
            marksProfileMeasure n n (stableMarkEvent n a) *
              ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_kernelMass_lower]
    with n hn hmass a ha ha' H hH
  let C := assignedCube n a ×ˢ assignedCube n a
  let B := ENNReal.ofReal a⁻¹ ^ n * ENNReal.ofReal a⁻¹ ^ n
  let R := ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' H)
  have hapos : 0 < a := by linarith
  have ha₀ : a ∈ Ioc 0 1 := ⟨hapos, ha'.le⟩
  have hC : MeasurableSet C := (measurableSet_assignedCube n a).prod
    (measurableSet_assignedCube n a)
  have hbox (z : AssignedPair n) (hz : z ∈ C) :
      (∀ i, z.1 i ∈ Ico 0 1) ∧ (∀ i, z.2 i ∈ Ico 0 1) :=
    ⟨fun i ↦ ⟨(hz.1 i (mem_univ i)).1, (hz.1 i (mem_univ i)).2.trans_lt ha'⟩,
      fun i ↦ ⟨(hz.2 i (mem_univ i)).1, (hz.2 i (mem_univ i)).2.trans_lt ha'⟩⟩
  have htop := weightedVolume_shape_le (show 0 < n by omega) hC hbox hH
  have hden : marksProfileMeasure n n (stableMarkEvent n a) = B * kernelMass n C := by
    have h := measure_stable_assigned_eq_integral (n := n) ha₀ (A := univ) MeasurableSet.univ
    simpa only [mem_univ, true_and, ofPred_mem_eq, univ_inter, B, kernelMass, C] using h
  change marksProfileMeasure n n
    {p | discountedAssigned a (assignedCells (diagonal n) p) ∈ assignedShape ⁻¹' H ∧
      p ∈ stableMarkEvent n a} ≤ _
  rw [measure_stable_assigned_eq_integral ha₀ (hH.preimage (measurable_assignedShape n)), hden,
    inter_comm]
  change B * kernelMass n (C ∩ assignedShape ⁻¹' H) ≤ _
  refine (mul_le_mul_right (a := B) htop).trans ?_
  have hcoeff :
      ENNReal.ofReal (Real.exp ((n : ℝ) + 17 / 8) / (n : ℝ) ^ n) =
        ENNReal.ofReal (4 * Real.exp (768 + 17 / 8)) *
          (ENNReal.ofReal (Real.exp ((n : ℝ) - 768) / (n : ℝ) ^ n) *
          (1 / 2 * (1 / 2 : ℝ≥0∞))) := by
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [show (1 / 2 * (1 / 2 : ℝ≥0∞)) = ENNReal.ofReal (1 / 4) by
      rw [hhalf, ← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num,
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) (by positivity)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 4 * Real.exp (768 + 17 / 8) * (Real.exp ((n : ℝ) - 768) / (n : ℝ) ^ n * (1 / 4)) =
      Real.exp (768 + 17 / 8) * Real.exp ((n : ℝ) - 768) / (n : ℝ) ^ n by ring,
      ← Real.exp_add]
    congr 2
    ring
  rw [hcoeff]
  change B * ((↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) *
    (ENNReal.ofReal (4 * Real.exp (768 + 17 / 8)) *
      (ENNReal.ofReal (Real.exp ((n : ℝ) - 768) / (n : ℝ) ^ n) *
        (1 / 2 * (1 / 2 : ℝ≥0∞)))) * R) ≤ _
  calc
    _ ≤ B * ((↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (4 * Real.exp (768 + 17 / 8)) * kernelMass n C) * R) := by
      gcongr
      exact hmass a ha
    _ = _ := by
      change _ = (↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.exp (768 + 17 / 8)) *
        (B * kernelMass n C) * R
      ac_rfl

end MarketFirstBridge.StableCountSeparation

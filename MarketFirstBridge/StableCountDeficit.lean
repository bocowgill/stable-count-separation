/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountDetector
public import MarketFirstBridge.StableCountTilt

/-! # Deterministic bounds for the conditional rectangle mean -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

/-- An off-diagonal cell hits the test rectangle after avoiding its blocking rectangle
with this probability. The overlap of the two rectangles is removed in the numerator. -/
noncomputable def cellProbability (s t x y : ℝ) : ℝ :=
  (s * t - min x s * min y t) / (1 - x * y)

private theorem cellProbability_le {s t x y : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y ≤ 1 / 2) :
    cellProbability s t x y ≤ s * t - min x s * min y t + 2 * (s * t) * (x * y) := by
  let z := x * y
  let p := s * t
  let b := min x s * min y t
  have hz : 0 ≤ z := mul_nonneg hx hy
  have hz' : z ≤ 1 / 2 := hxy
  have hp : 0 ≤ p := mul_nonneg hs ht
  have hb₀ : 0 ≤ b := mul_nonneg (le_min hx hs) (le_min hy ht)
  have hb₁ : b ≤ p := mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hy ht) hs
  change (p - b) / (1 - z) ≤ p - b + 2 * p * z
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith [mul_nonneg hb₀ hz, mul_nonneg (mul_nonneg hp hz) (show 0 ≤ 1 - 2 * z by linarith)]

private theorem sum_erase_le_sum {n : ℕ} {f : Fin n → ℝ} (i : Fin n)
    (hf : ∀ j, 0 ≤ f j) : ∑ j ∈ Finset.univ.erase i, f j ≤ ∑ j, f j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦ hf j

/-- An upper bound with an explicit denominator correction. The diagonal omissions
can only reduce the off-diagonal sum. -/
theorem sum_cellProbability_le {n : ℕ} {s t : ℝ} {x y : Fin n → ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxy : ∀ i j, x i * y j ≤ 1 / 2) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, cellProbability s t (x i) (y j)) ≤
      (n : ℝ) ^ 2 * s * t - (∑ i, min (x i) s) * (∑ j, min (y j) t) +
        2 * (s * t) * ((∑ i, x i) * ∑ j, y j) := by
  let f (i j : Fin n) := s * t - min (x i) s * min (y j) t + 2 * (s * t) * (x i * y j)
  have hf (i j : Fin n) : 0 ≤ f i j := by
    have h := mul_le_mul (min_le_right (x i) s) (min_le_right (y j) t) (le_min (hy j) ht) hs
    exact add_nonneg (sub_nonneg.mpr h)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hs ht)) (mul_nonneg (hx i) (hy j)))
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, f i j :=
      Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ cellProbability_le hs ht (hx i) (hy j) (hxy i j)
    _ ≤ ∑ i, ∑ j, f i j := Finset.sum_le_sum fun i _ ↦ sum_erase_le_sum i (hf i)
    _ = _ := by
      simp only [f]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Round a coordinate down to the detector grid. -/
theorem exists_gridCoord_below {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∃ i : Fin (n ^ 3 + 1), gridCoord i ≤ s ∧ s - gridCoord i ≤ 1 / (n : ℝ) ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let h : ℝ := (n : ℝ) ^ 3
  have hh : 0 < h := by dsimp [h]; positivity
  let k : ℕ := ⌊s * h⌋₊
  have hk₀ : (k : ℝ) ≤ s * h := Nat.floor_le (mul_nonneg hs.1 hh.le)
  have hk₁ : s * h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n ^ 3 := by
    have hk : (k : ℝ) ≤ (n : ℝ) ^ 3 := hk₀.trans (mul_le_of_le_one_left hh.le hs.2)
    exact_mod_cast hk
  refine ⟨⟨k, Nat.lt_succ_iff.mpr hkn⟩, (div_le_iff₀ hh).mpr hk₀, ?_⟩
  change s - (k : ℝ) / h ≤ 1 / h
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hh]
  simpa only [add_comm] using hk₁.le

/-- A deficit with a small amount of slack also appears on the finite grid. -/
theorem mem_detectorMarks_of_rectangle {n : ℕ} (hn : 0 < n) {s t d : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) {p : MarksProfile n n}
    (harea : (n : ℝ) ^ 2 * s * t ≤ 2 * n)
    (hdef : rectangleCount s t p ≤ (n : ℝ) ^ 2 * s * t - (d + 2 / n)) :
    p ∈ detectorMarks n d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi, hi'⟩ := exists_gridCoord_below hn hs
  obtain ⟨j, hj, hj'⟩ := exists_gridCoord_below hn ht
  have hlo : (n : ℝ) ^ 2 * gridCoord i * gridCoord j ≤ (n : ℝ) ^ 2 * s * t :=
    mul_le_mul (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) hj (gridCoord_mem_Icc j).1
      (mul_nonneg (sq_nonneg _) hs.1)
  have hloss : s * t - gridCoord i * gridCoord j ≤ 2 / (n : ℝ) ^ 3 := by
    calc
      _ = (s - gridCoord i) * t + gridCoord i * (t - gridCoord j) := by ring
      _ ≤ 1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 :=
        add_le_add ((mul_le_of_le_one_right (sub_nonneg.mpr hi) ht.2).trans hi')
          ((mul_le_of_le_one_left (sub_nonneg.mpr hj) (gridCoord_mem_Icc i).2).trans hj')
      _ = _ := by ring
  have hloss' := mul_le_mul_of_nonneg_left hloss (sq_nonneg (n : ℝ))
  have hmul : (n : ℝ) ^ 2 * (2 / (n : ℝ) ^ 3) = 2 / (n : ℝ) := by field_simp
  rw [hmul, mul_sub] at hloss'
  have hcount := rectangleCount_mono hi hj p
  exact mem_iUnion.mpr ⟨(i, j), hlo.trans harea, by linarith⟩

end MarketFirstBridge.StableCountSeparation

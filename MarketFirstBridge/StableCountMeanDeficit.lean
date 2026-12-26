/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountAssignedDensity
public import MarketFirstBridge.StableCountConditionalTail
public import MarketFirstBridge.StableCountGoodShape

/-! # A planted profile with good assigned marks has a deficit in its test rectangle -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

private theorem clipMean_bounds : clipMean ∈ Icc (0 : ℝ) 1 := by
  unfold clipMean
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  · linarith [Real.exp_nonneg (-1)]

/-- A positive constant for the first-order deficit, with slack. -/
noncomputable def deficitCoefficient : ℝ := Real.exp (-1) * clipMean / 2

theorem deficitCoefficient_pos : 0 < deficitCoefficient := by
  have hm : 0 < clipMean := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  unfold deficitCoefficient
  positivity

theorem pairCDF_deficit {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    deficitCoefficient * ε ≤ clipMean ^ 2 - pairCDF (Real.exp (-ε)) := by
  let a := Real.exp (-ε)
  have ha₀ : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε.1)
  have haε : ε / 2 ≤ 1 - a := by
    have hi : a ≤ (1 + ε)⁻¹ := by
      rw [show a = (Real.exp ε)⁻¹ from Real.exp_neg _, inv_eq_one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith [hε.1])
        (by linarith [Real.add_one_le_exp ε])
    have h : (1 + ε)⁻¹ ≤ 1 - ε / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith [hε.1])]
      nlinarith [mul_nonneg hε.1 (sub_nonneg.mpr hε.2)]
    linarith [hi.trans h]
  have he : Real.exp (-1) * (1 - a) ≤ Real.exp (-a) - Real.exp (-1) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 - a)) (Real.exp_nonneg (-1))
    rw [← Real.exp_add, show -1 + (1 - a) = -a by ring] at h
    linarith
  have h₀ : 0 ≤ Real.exp (-a) - Real.exp (-1) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_exp.mpr (by linarith)
  have h₁ : clipMean ≤ clipMean + (1 - Real.exp (-a)) := by
    linarith [Real.exp_le_one_iff.mpr (show -a ≤ 0 by linarith)]
  calc
    _ = (Real.exp (-1) * (ε / 2)) * clipMean := by unfold deficitCoefficient; ring
    _ ≤ (Real.exp (-a) - Real.exp (-1)) * (clipMean + (1 - Real.exp (-a))) :=
      mul_le_mul ((mul_le_mul_of_nonneg_left haε (Real.exp_nonneg _)).trans he) h₁
        clipMean_bounds.1 h₀
    _ = _ := by change _ = clipMean ^ 2 - pairCDF a; unfold clipMean pairCDF; ring

private theorem min_score_sum {n : ℕ} {x : AssignedVector n} {s : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hx : ∀ i, 0 ≤ x i) (hA : (n : ℝ) * s = ∑ i, x i) :
    (∑ i, min (x i) s) = (∑ i, x i) * clipAverage (fun i ↦ x i / s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpoint (i : Fin n) : min (x i) s = s * clippedScore (x i / s) := by
    unfold clippedScore
    rw [max_eq_right (div_nonneg (hx i) hs.le), mul_min_of_nonneg _ _ hs.le,
      mul_div_cancel₀ _ hs.ne', mul_one]
  simp_rw [hpoint, ← Finset.mul_sum]
  rw [← hA]
  unfold clipAverage
  field_simp

/-- The conditional mean of the rectangle count, including its deterministic diagonal terms. -/
noncomputable def plantedMean {n : ℕ} (a s t : ℝ) (u : Fin n → MarksCell) : ℝ :=
  (∑ i, (markTest s t).indicator (1 : MarksCell → ℝ) (u i)) +
    ∑ e : OffDiagonal n, cellProbability s t (a * (u e.val.1).1.val) (a * (u e.val.2).2.val)

/-- Good shapes make the planted mean smaller than the ordinary rectangle mean by
the prescribed margin. -/
theorem plantedMean_le_of_goodShape {n : ℕ} (hn : 0 < n) {a h L margin : ℝ}
    (ha : a ∈ Ioc 0 1) (hh : h ∈ Icc 0 (1 / 6)) (hL : 0 ≤ L)
    (hmax : 16 * L ^ 2 ≤ n)
    (hmargin : margin + 8 ≤ (n : ℝ) * (clipMean ^ 2 - pairCDF a - 10 * h))
    (u : Fin n → MarksCell) (hgood : assignedShape (discountedAssigned a u) ∈ goodShape n a h L) :
    let s := (∑ i, a * (u i).1.val) / n
    let t := (∑ i, a * (u i).2.val) / n
    s ∈ Icc 0 1 ∧ t ∈ Icc 0 1 ∧
      (n : ℝ) ^ 2 * s * t ≤ 2 * n ∧
      plantedMean a s t u ≤ (n : ℝ) ^ 2 * s * t - margin := by
  let x := (discountedAssigned a u).1
  let y := (discountedAssigned a u).2
  let A := ∑ i, x i
  let B := ∑ i, y i
  let s := A / (n : ℝ)
  let t := B / (n : ℝ)
  let S := A * B
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx (i : Fin n) : x i ∈ Icc 0 1 := ⟨mul_nonneg ha.1.le (u i).1.property.1,
    (mul_le_of_le_one_left (u i).1.property.1 ha.2).trans (u i).1.property.2⟩
  have hy (i : Fin n) : y i ∈ Icc 0 1 := ⟨mul_nonneg ha.1.le (u i).2.property.1,
    (mul_le_of_le_one_left (u i).2.property.1 ha.2).trans (u i).2.property.2⟩
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ (hx i).1
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ (hy i).1
  have hnA : A ≤ n := by simpa [A] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hx i).2)
  have hnB : B ≤ n := by simpa [B] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hy i).2)
  have hs : s ∈ Icc 0 1 := ⟨div_nonneg hA hn'.le, (div_le_one hn').mpr hnA⟩
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg hB hn'.le, (div_le_one hn').mpr hnB⟩
  have hS := abs_le.mp hgood.1
  change -(3 * h) ≤ S / n - 1 ∧ S / n - 1 ≤ 3 * h at hS
  have hS₀ : (n : ℝ) / 2 ≤ S :=
    (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr (by
      have hl : 1 / 2 ≤ S / n := by linarith [hS.1, hh.2]
      nlinarith [(le_div_iff₀ hn').mp hl])
  have hS₁ : S ≤ 2 * n := by
    have hu : S / n ≤ 2 := by linarith [hS.2, hh.2]
    exact (div_le_iff₀ hn').mp hu
  have hAp : 0 < A := by
    by_contra! hz
    have : A = 0 := le_antisymm hz hA
    simp [S, this] at hS₀
    linarith
  have hBp : 0 < B := by
    by_contra! hz
    have : B = 0 := le_antisymm hz hB
    simp [S, this] at hS₀
    linarith
  have hsp : 0 < s := div_pos hAp hn'
  have htp : 0 < t := div_pos hBp hn'
  have harea : (n : ℝ) ^ 2 * s * t = S := by unfold s t S; field_simp
  have hchart : assignedShape (discountedAssigned a u) =
      (S / n, fun i ↦ x i / s, fun i ↦ y i / t) := by
    unfold assignedShape s t S A B x y
    simp only [div_div_eq_mul_div, mul_comm (n : ℝ)]
  rw [hchart] at hgood
  obtain ⟨hclose, hmx, hmy, hcx, hcy, hpair⟩ := hgood
  have hnx (i : Fin n) : x i ≤ s * (2 * L) := by
    rw [mul_comm]
    exact (div_le_iff₀ hsp).mp (hmx i)
  have hny (i : Fin n) : y i ≤ t * (2 * L) := by
    rw [mul_comm]
    exact (div_le_iff₀ htp).mp (hmy i)
  have hst : s * t ≤ 2 / (n : ℝ) := by
    apply (le_div_iff₀ hn').mpr
    have hh := hS₁
    rw [← harea] at hh
    apply le_of_mul_le_mul_right _ hn'
    nlinarith only [hh]
  have hbnd (i j : Fin n) : x i * y j ≤ 1 / 2 := by
    calc
      _ ≤ (s * (2 * L)) * (t * (2 * L)) := mul_le_mul (hnx i) (hny j) (hy j).1
        (mul_nonneg hs.1 (by positivity))
      _ = 4 * L ^ 2 * (s * t) := by ring
      _ ≤ 4 * L ^ 2 * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hst (by positivity)
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ hn']; linarith
  let X := (fun i ↦ x i / s)
  let Y := (fun i ↦ y i / t)
  have hsx := min_score_sum hn hsp (fun i ↦ (hx i).1) (s := s)
    (show (n : ℝ) * s = A by dsimp [s]; field_simp)
  have hsy := min_score_sum hn htp (fun i ↦ (hy i).1) (s := t)
    (show (n : ℝ) * t = B by dsimp [t]; field_simp)
  have hm₁ (v : AssignedVector n) : clipAverage v ∈ Icc 0 1 := by
    unfold clipAverage
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (clippedScore_mem_Icc (v i)).1) hn'.le,
      (div_le_one hn').mpr ?_⟩
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (clippedScore_mem_Icc (v i)).2)
  have hmul : (n : ℝ) * (clipMean ^ 2 - 7 * h) ≤ S * clipAverage X * clipAverage Y := by
    have hh₀ : 0 ≤ h := hh.1
    change clipMean - 2 * h ≤ clipAverage X at hcx
    change clipMean - 2 * h ≤ clipAverage Y at hcy
    have he₁ := mul_le_mul (show clipMean - clipAverage X ≤ 2 * h by linarith) clipMean_bounds.2
      clipMean_bounds.1 (show 0 ≤ 2 * h by positivity)
    have he₂ := mul_le_mul (show clipMean - clipAverage Y ≤ 2 * h by linarith) (hm₁ X).2
      (hm₁ X).1 (show 0 ≤ 2 * h by positivity)
    have hc : clipMean ^ 2 - 4 * h ≤ clipAverage X * clipAverage Y := by linarith
    have hnS : n * (1 - 3 * h) ≤ S := by
      have he : 1 - 3 * h ≤ S / n := by linarith [hS.1]
      simpa only [mul_comm] using (le_div_iff₀ hn').mp he
    have ha' := mul_le_mul_of_nonneg_right hnS (mul_nonneg (hm₁ X).1 (hm₁ Y).1)
    have hprod : clipAverage X * clipAverage Y ≤ 1 :=
      (mul_le_of_le_one_left (hm₁ Y).1 (hm₁ X).2).trans (hm₁ Y).2
    have he₃ := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (n : ℝ) * (3 * h) by positivity)
    have he₄ := mul_le_mul_of_nonneg_left hc hn'.le
    linarith
  have hdiag : (∑ i, (markTest s t).indicator (1 : MarksCell → ℝ) (u i)) =
      (n : ℝ) * pairAverage a (X, Y) := by
    unfold pairAverage
    rw [mul_div_cancel₀ _ hn'.ne']
    apply Finset.sum_congr rfl
    intro i _
    have hx' : (u i).1.val ≤ s ↔ X i ≤ a := by
      change _ ↔ ((a * (u i).1.val) / s ≤ a)
      rw [div_le_iff₀ hsp, mul_le_mul_iff_right₀ ha.1]
    have hy' : (u i).2.val ≤ t ↔ Y i ≤ a := by
      change _ ↔ ((a * (u i).2.val) / t ≤ a)
      rw [div_le_iff₀ htp, mul_le_mul_iff_right₀ ha.1]
    simp [markTest, Set.indicator_apply, hx', hy']
  have hupper := sum_offCellProbability_le hs.1 ht.1 (fun i ↦ (hx i).1) (fun i ↦ (hy i).1) hbnd
  have hst' : 2 * (s * t) ≤ 4 / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hsmall := mul_le_mul hst'
    hS₁ (mul_nonneg hA hB) (show 0 ≤ 4 / (n : ℝ) by positivity)
  have herror : 2 * (s * t) * S ≤ 8 := hsmall.trans_eq (by field_simp; norm_num)
  change s ∈ Icc 0 1 ∧ t ∈ Icc 0 1 ∧ (n : ℝ) ^ 2 * s * t ≤ 2 * n ∧
    plantedMean a s t u ≤ (n : ℝ) ^ 2 * s * t - margin
  refine ⟨hs, ht, harea ▸?_, ?_⟩
  · exact hS₁
  · unfold plantedMean
    rw [hdiag]
    change _ + (∑ e : OffDiagonal n, cellProbability s t (x e.val.1) (y e.val.2)) ≤ _
    rw [hsx, hsy] at hupper
    have hp := mul_le_mul_of_nonneg_left
      (show pairAverage a (X, Y) ≤ pairCDF a + 3 * h from hpair) hn'.le
    change ((n : ℝ) * _) ≤ _ at hp
    linarith [show A * clipAverage X * (B * clipAverage Y) = S * clipAverage X * clipAverage Y by
      unfold S; ring]

end MarketFirstBridge.StableCountSeparation

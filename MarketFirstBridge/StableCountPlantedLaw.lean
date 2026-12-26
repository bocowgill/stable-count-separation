/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountDetector
public import MarketFirstBridge.StableCountTilt
public import MarketFirstBridge.TargetFourAssignmentLaw

/-! # Disintegrating a balanced market along the diagonal matching -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

/-- The diagonal matching in the uniform-mark model. -/
abbrev diagonal (n : ℕ) : Matching n n := (Equiv.refl (Fin n)).toEmbedding

/-- The positions of cells outside the diagonal matching. -/
abbrev OffDiagonal (n : ℕ) := OffAssignment (diagonal n)

/-- Conditional on the diagonal cells, an off-diagonal cell must avoid its blocking rectangle. -/
def permittedCell {n : ℕ} (a : ℝ) (u : Fin n → MarksCell) (e : OffDiagonal n) : Set MarksCell :=
  {z | ¬ ((z.1 : ℝ) < a * (u e.val.1).1 ∧ (z.2 : ℝ) < a * (u e.val.2).2)}

theorem measurableSet_permittedCell {n : ℕ} (a : ℝ) (u : Fin n → MarksCell)
    (e : OffDiagonal n) : MeasurableSet (permittedCell a u e) :=
  ((measurableSet_lt (measurable_subtypeVal.comp measurable_fst) measurable_const).inter
    (measurableSet_lt (measurable_subtypeVal.comp measurable_snd) measurable_const)).compl

theorem measureReal_permittedCell {n : ℕ} {a : ℝ} (ha : a ∈ Icc 0 1)
    (u : Fin n → MarksCell) (e : OffDiagonal n) :
    marksCellMeasure.real (permittedCell a u e) =
      1 - (a * (u e.val.1).1.val) * (a * (u e.val.2).2.val) := by
  let x : unitInterval :=
    ⟨a * (u e.val.1).1, mul_nonneg ha.1 (u e.val.1).1.property.1,
      (mul_le_of_le_one_left (u e.val.1).1.property.1 ha.2).trans (u e.val.1).1.property.2⟩
  let y : unitInterval :=
    ⟨a * (u e.val.2).2, mul_nonneg ha.1 (u e.val.2).2.property.1,
      (mul_le_of_le_one_left (u e.val.2).2.property.1 ha.2).trans (u e.val.2).2.property.2⟩
  change marksCellMeasure.real (Iio x ×ˢ Iio y)ᶜ = 1 - _
  rw [measureReal_compl (measurableSet_Iio.prod measurableSet_Iio), probReal_univ,
    marksCellMeasure, measureReal_prod_prod]
  simp [measureReal_def, unitInterval.volume_Iio, x, y,
    ENNReal.toReal_ofReal (mul_nonneg ha.1 (u e.val.1).1.property.1),
    ENNReal.toReal_ofReal (mul_nonneg ha.1 (u e.val.2).2.property.1)]

/-- Merge the diagonal and off-diagonal cells into a profile. -/
def assembleProfile {n : ℕ} (u : Fin n → MarksCell) (v : OffDiagonal n → MarksCell) :
    MarksProfile n n :=
  fun i j ↦ if h : j = i then u i else v ⟨(i, j), h⟩

theorem measurable_assembleProfile (n : ℕ) :
    Measurable (fun z : (Fin n → MarksCell) × (OffDiagonal n → MarksCell) ↦
      assembleProfile z.1 z.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  by_cases h : j = i
  · simpa only [assembleProfile, dite_eq_left h, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_fst :
        Measurable (Prod.fst : (Fin n → MarksCell) × (OffDiagonal n → MarksCell) → _))
  · simpa only [assembleProfile, dite_eq_right h, Function.comp_def] using
      (measurable_pi_apply (⟨(i, j), h⟩ : OffDiagonal n)).comp (measurable_snd :
        Measurable (Prod.snd : (Fin n → MarksCell) × (OffDiagonal n → MarksCell) → _))

theorem assembleProfile_splitAssignedCells {n : ℕ} (p : MarksProfile n n) :
    assembleProfile (splitAssignedCells (diagonal n) p).1
      (splitAssignedCells (diagonal n) p).2 = p := by
  funext i j
  by_cases h : j = i
  · subst j
    simp [assembleProfile, splitAssignedCells, assignedCells]
  · simp [assembleProfile, splitAssignedCells, h]

/-- A diagonal-stability event, with any measurable profile constraint, is integrated over
the diagonal cells against the restricted product laws of the other cells. -/
theorem measure_stable_inter_eq_lintegral {n : ℕ} (a : ℝ)
    {E : Set (MarksProfile n n)} (hE : MeasurableSet E) :
    marksProfileMeasure n n
      {p | p ∈ E ∧ MarksStable (fun i j ↦ (p i j).1.val)
        (fun i j ↦ (p i j).2.val) a (diagonal n)} =
      ∫⁻ u, (Measure.pi fun e : OffDiagonal n ↦
        marksCellMeasure.restrict (permittedCell a u e)) {v | assembleProfile u v ∈ E}
        ∂Measure.pi (fun _ : Fin n ↦ marksCellMeasure) := by
  let S : Set ((Fin n → MarksCell) × (OffDiagonal n → MarksCell)) :=
    {z | assembleProfile z.1 z.2 ∈ E ∧ ∀ e, z.2 e ∈ permittedCell a z.1 e}
  have hS : MeasurableSet S := by
    rw [show S = (fun z ↦ assembleProfile z.1 z.2) ⁻¹' E ∩
      ⋂ e : OffDiagonal n, {z | z.2 e ∈ permittedCell a z.1 e} by ext z; simp [S]]
    apply (hE.preimage (measurable_assembleProfile n)).inter (MeasurableSet.iInter fun e ↦ ?_)
    have hmeasX : Measurable (fun z : (Fin n → MarksCell) × (OffDiagonal n → MarksCell) ↦
        ((z.2 e).1 : ℝ)) := by fun_prop
    have hmeasY : Measurable (fun z : (Fin n → MarksCell) × (OffDiagonal n → MarksCell) ↦
        ((z.2 e).2 : ℝ)) := by fun_prop
    exact ((measurableSet_lt hmeasX (by fun_prop)).inter
      (measurableSet_lt hmeasY (by fun_prop))).compl
  have hpre : splitAssignedCells (diagonal n) ⁻¹' S =
      {p | p ∈ E ∧ MarksStable (fun i j ↦ (p i j).1.val)
        (fun i j ↦ (p i j).2.val) a (diagonal n)} := by
    ext p
    simp only [S, mem_preimage, mem_ofPred_eq, assembleProfile_splitAssignedCells]
    refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    · intro i j hj hX hY
      exact h.2 ⟨(i, j), hj⟩ ⟨hX, hY j rfl⟩
    · intro e hxy
      exact h.2 e.val.1 e.val.2 e.property hxy.1 fun k hk ↦ by
        change k = e.val.2 at hk
        subst k
        exact hxy.2
  rw [← hpre, (measurePreserving_splitAssignedCells (diagonal n)).measure_preimage
    hS.nullMeasurableSet, Measure.prod_apply hS]
  apply lintegral_congr
  intro u
  rw [← Measure.restrict_pi_pi, Measure.restrict_apply]
  · congr 1
    ext v
    simp [S, Set.pi]
  · apply hE.preimage
    exact (measurable_assembleProfile n).comp (measurable_const.prodMk measurable_id)

/-- Integrating the permitted off-diagonal product over its full domain gives the exact
stability kernel on the discounted marks. -/
theorem restrictedOffCells_univ {n : ℕ} {a : ℝ} (ha : a ∈ Icc 0 1) (u : Fin n → MarksCell) :
    (Measure.pi fun e : OffDiagonal n ↦ marksCellMeasure.restrict (permittedCell a u e)) univ =
      ENNReal.ofReal (stabilityKernel (fun i ↦ a * (u i).1.val) fun i ↦ a * (u i).2.val) := by
  classical
  let f (i j : Fin n) := 1 - (a * (u i).1.val) * (a * (u j).2.val)
  have hf (i j : Fin n) : 0 ≤ f i j := by
    apply sub_nonneg.mpr
    refine (mul_le_of_le_one_left ?_ ?_).trans ?_
    · exact mul_nonneg ha.1 (u j).2.property.1
    · exact (mul_le_of_le_one_left (u i).1.property.1 ha.2).trans (u i).1.property.2
    · exact (mul_le_of_le_one_left (u j).2.property.1 ha.2).trans (u j).2.property.2
  have he (e : OffDiagonal n) : marksCellMeasure (permittedCell a u e) =
      ENNReal.ofReal (f e.val.1 e.val.2) := by
    unfold f
    rw [← measureReal_permittedCell ha u e, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Measure.pi_univ]
  simp_rw [Measure.restrict_apply_univ, he]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hf _ _)]
  congr 1
  let g (e : Fin n × Fin n) := if e.2 ≠ e.1 then f e.1 e.2 else 1
  have hg := Fintype.prod_subtype_mul_prod_subtype (fun e : Fin n × Fin n ↦ e.2 ≠ e.1) g
  have htrue (e : OffDiagonal n) : g e.val = f e.val.1 e.val.2 := ite_eq_left e.property
  have hfalse (e : {e : Fin n × Fin n // ¬ e.2 ≠ e.1}) : g e.val = 1 := ite_eq_right e.property
  simp only [hfalse, Finset.prod_const_one, mul_one] at hg
  change (∏ e : OffDiagonal n, g e.val) = _ at hg
  simp only [htrue] at hg
  rw [hg, Fintype.prod_prod_type]
  unfold stabilityKernel
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.filter_ne, Finset.prod_filter]
  simp only [g, f, ne_comm]

/-- Diagonal stability has the expected conditional-kernel integral under ordinary sampling. -/
theorem measure_stable_diagonal {n : ℕ} {a : ℝ} (ha : a ∈ Icc 0 1) :
    marksProfileMeasure n n
      {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) a (diagonal n)} =
      ∫⁻ u, ENNReal.ofReal (stabilityKernel (fun i ↦ a * (u i).1.val) fun i ↦ a * (u i).2.val)
        ∂Measure.pi (fun _ : Fin n ↦ marksCellMeasure) := by
  have h := measure_stable_inter_eq_lintegral (n := n) a (E := univ) MeasurableSet.univ
  simpa only [mem_univ, true_and, ofPred_true, restrictedOffCells_univ ha] using h

end MarketFirstBridge.StableCountSeparation

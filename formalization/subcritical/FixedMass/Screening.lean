import FixedMass.Activation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Deterministic support geometry and the nonlocal IMS identity used
by the screening construction in v9, §2. -/

open Set
open scoped BigOperators

noncomputable section
namespace FixedMass

section Geometry

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

def screeningRegion (width δ : ℝ) (centres : Fin n → X) (marks : Fin n → ℝ)
    (energy : X → ℝ) : Set X :=
  {x | (∃ j, marks j ≤ activationProbability δ (energy (centres j)) ∧
      dist x (centres j) ≤ 2 * width) ∨
    ∀ j, width / 8 < dist x (centres j)}

/-- In the manuscript `width = B * r`. -/
def addScreeningPotential (r width δ : ℝ) (centres : Fin n → X) (marks : Fin n → ℝ)
    (energy : X → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ screeningRegion width δ centres marks energy then 2 * r⁻¹ ^ 2 else 0

theorem addScreeningPotential_nonneg (r width δ : ℝ) (centres : Fin n → X)
    (marks : Fin n → ℝ) (energy : X → ℝ) (x : X) :
    0 ≤ addScreeningPotential r width δ centres marks energy x := by
  unfold addScreeningPotential
  split <;> positivity

theorem addScreeningPotential_le (r width δ : ℝ) (centres : Fin n → X)
    (marks : Fin n → ℝ) (energy : X → ℝ) (x : X) :
    addScreeningPotential r width δ centres marks energy x ≤ 2 * r⁻¹ ^ 2 := by
  unfold addScreeningPotential
  split
  · exact le_rfl
  · positivity

theorem measurableSet_screeningRegion [MeasurableSpace X] [BorelSpace X]
    (width δ : ℝ) (centres : Fin n → X) (marks : Fin n → ℝ) (energy : X → ℝ) :
    MeasurableSet (screeningRegion width δ centres marks energy) := by
  classical
  have hA : MeasurableSet (⋃ j : Fin n,
      if marks j ≤ activationProbability δ (energy (centres j)) then
        Metric.closedBall (centres j) (2 * width) else ∅) := by
    apply MeasurableSet.iUnion
    intro j
    split
    · exact Metric.isClosed_closedBall.measurableSet
    · exact MeasurableSet.empty
  have hB : MeasurableSet (⋂ j : Fin n, (Metric.closedBall (centres j) (width / 8))ᶜ) :=
    MeasurableSet.iInter fun _ ↦ Metric.isClosed_closedBall.measurableSet.compl
  have hEq : screeningRegion width δ centres marks energy =
      (⋃ j : Fin n,
        if marks j ≤ activationProbability δ (energy (centres j)) then
          Metric.closedBall (centres j) (2 * width) else ∅) ∪
        (⋂ j : Fin n, (Metric.closedBall (centres j) (width / 8))ᶜ) := by
    ext x
    simp only [screeningRegion, mem_setOf_eq, mem_union, mem_iUnion, mem_iInter, mem_compl_iff,
      Metric.mem_closedBall, not_le, or_congr_left]
    apply or_congr ?_ Iff.rfl
    apply exists_congr
    intro j
    by_cases hj : marks j ≤ activationProbability δ (energy (centres j)) <;> simp [hj]
  rw [hEq]
  exact hA.union hB

theorem measurable_addScreeningPotential [MeasurableSpace X] [BorelSpace X]
    (r width δ : ℝ) (centres : Fin n → X) (marks : Fin n → ℝ) (energy : X → ℝ) :
    Measurable (addScreeningPotential r width δ centres marks energy) := by
  unfold addScreeningPotential
  exact Measurable.ite (measurableSet_screeningRegion width δ centres marks energy)
    measurable_const measurable_const

/-- Candidate centres, marks and the pre-modification Rayleigh tests
may all depend measurably on the input. -/
theorem measurable_screeningPotential_uncurry [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {Ω : Type*} [MeasurableSpace Ω]
    (r width δ : ℝ) (centres : Ω → Fin n → X) (marks : Ω → Fin n → ℝ)
    (energy : Ω → X → ℝ) (hCentre : ∀ j, Measurable (fun ω ↦ centres ω j))
    (hMark : ∀ j, Measurable (fun ω ↦ marks ω j))
    (hEnergy : ∀ j, Measurable (fun ω ↦ energy ω (centres ω j))) :
    Measurable (fun z : Ω × X ↦
      addScreeningPotential r width δ (centres z.1) (marks z.1) (energy z.1) z.2) := by
  have hDist (j : Fin n) : Measurable (fun z : Ω × X ↦ dist z.2 (centres z.1 j)) :=
    continuous_dist.measurable.comp (measurable_snd.prodMk ((hCentre j).comp measurable_fst))
  have hA (j : Fin n) : MeasurableSet {z : Ω × X |
      marks z.1 j ≤ activationProbability δ (energy z.1 (centres z.1 j)) ∧
      dist z.2 (centres z.1 j) ≤ 2 * width} :=
    (measurableSet_le ((hMark j).comp measurable_fst)
      ((activationProbability_continuous δ).measurable.comp ((hEnergy j).comp measurable_fst))).inter
      (measurableSet_le (hDist j) measurable_const)
  have hB (j : Fin n) : MeasurableSet {z : Ω × X | width / 8 < dist z.2 (centres z.1 j)} :=
    measurableSet_lt measurable_const (hDist j)
  have hSet : MeasurableSet {z : Ω × X |
      z.2 ∈ screeningRegion width δ (centres z.1) (marks z.1) (energy z.1)} := by
    have hEq : {z : Ω × X |
        z.2 ∈ screeningRegion width δ (centres z.1) (marks z.1) (energy z.1)} =
      (⋃ j : Fin n, {z : Ω × X |
      marks z.1 j ≤ activationProbability δ (energy z.1 (centres z.1 j)) ∧
      dist z.2 (centres z.1 j) ≤ 2 * width}) ∪
      ⋂ j : Fin n, {z : Ω × X | width / 8 < dist z.2 (centres z.1 j)} := by
      ext z
      simp [screeningRegion]
    rw [hEq]
    exact (MeasurableSet.iUnion hA).union (MeasurableSet.iInter hB)
  unfold addScreeningPotential
  exact Measurable.ite hSet measurable_const measurable_const

/-- Rayleigh infimum on unit tests whose support is contained in the
testing ball. The support assignment is kept generic so the theorem
also applies to the zero extensions of local form-domain tests. -/
def localRayleighInf {Test : Type*} (support : Test → Set X) (unit : Test → Prop)
    (form : Test → ℝ) (width : ℝ) (y : X) : ℝ :=
  sInf (form '' {v | unit v ∧ support v ⊆ Metric.closedBall y (width / 2)})

/-- A constant counterterm adds the same amount to each normalized
Rayleigh quotient. This gives affine dependence before applying
the smooth activation probability. -/
theorem localRayleighInf_add_const {Test : Type*} (support : Test → Set X)
    (unit : Test → Prop) (form : Test → ℝ) (width : ℝ) (y : X) (a : ℝ)
    (hNonempty : ∃ v, unit v ∧ support v ⊆ Metric.closedBall y (width / 2))
    (hBound : BddBelow (range form)) :
    localRayleighInf support unit (fun v ↦ form v + a) width y =
      localRayleighInf support unit form width y + a := by
  let S := {v | unit v ∧ support v ⊆ Metric.closedBall y (width / 2)}
  have hS : S.Nonempty := hNonempty
  have hF : BddBelow (form '' S) := hBound.mono (image_subset_range _ _)
  have hShift : BddBelow ((fun v ↦ form v + a) '' S) := by
    obtain ⟨b, hb⟩ := hF
    refine ⟨b + a, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact add_le_add_right (hb (mem_image_of_mem form hv)) a
  change sInf ((fun v ↦ form v + a) '' S) = sInf (form '' S) + a
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_csInf (hS.image form)
    rintro _ ⟨v, hv, rfl⟩
    exact sub_le_iff_le_add.mpr (csInf_le hShift (mem_image_of_mem _ hv))
  · apply le_csInf (hS.image _)
    rintro _ ⟨v, hv, rfl⟩
    exact add_le_add_right (csInf_le hF (mem_image_of_mem _ hv)) _

theorem continuous_localRayleighActivation_counterterm {Test : Type*} (support : Test → Set X)
    (unit : Test → Prop) (form : Test → ℝ) (width τ δ : ℝ) (y : X)
    (hNonempty : ∃ v, unit v ∧ support v ⊆ Metric.closedBall y (width / 2))
    (hBound : BddBelow (range form)) :
    Continuous (fun C : ℝ ↦
      activationProbability δ (localRayleighInf support unit (fun v ↦ form v + τ * C) width y)) := by
  simp_rw [localRayleighInf_add_const support unit form width y _ hNonempty hBound]
  exact (activationProbability_continuous δ).comp
    (continuous_const.add (continuous_const.mul continuous_id))

/-- If a partition patch has a low-energy unit test, every point of the
patch is covered by either an active centre or the uncovered-set rule. -/
theorem bad_patch_covered {Test : Type*} {support : Test → Set X} {unit : Test → Prop}
    {form : Test → ℝ} {width δ : ℝ} (hwidth : 0 ≤ width) (hδ : 0 < δ)
    (centres : Fin n → X) (marks : Fin n → ℝ) (hmarks : ∀ j, marks j ≤ 1)
    (hBound : BddBelow (range form)) {y : X} {v : Test} (hu : unit v)
    (hSupport : support v ⊆ Metric.closedBall y (width / 8))
    (hBad : form v < 4 * δ) :
    Metric.closedBall y (width / 8) ⊆
      screeningRegion width δ centres marks (localRayleighInf support unit form width) := by
  intro x hx
  by_cases hNone : ∀ j, width / 8 < dist x (centres j)
  · exact Or.inr hNone
  · push_neg at hNone
    obtain ⟨j, hj⟩ := hNone
    have hTest : support v ⊆ Metric.closedBall (centres j) (width / 2) := by
      intro z hz
      have hzy := Metric.mem_closedBall.mp (hSupport hz)
      have hxy := Metric.mem_closedBall.mp hx
      have ht₁ := dist_triangle z y (centres j)
      have ht₂ := dist_triangle y x (centres j)
      rw [dist_comm y x] at ht₂
      exact Metric.mem_closedBall.mpr (by linarith)
    have hLow : localRayleighInf support unit form width (centres j) ≤ 4 * δ := by
      unfold localRayleighInf
      have hRange : form '' {v | unit v ∧ support v ⊆ Metric.closedBall
          (centres j) (width / 2)} ⊆ range form := by
        rintro _ ⟨v, _, rfl⟩
        exact mem_range_self v
      exact (csInf_le (hBound.mono hRange) ⟨v, ⟨hu, hTest⟩, rfl⟩).trans hBad.le
    exact Or.inl ⟨j, by rw [activationProbability_eq_one hδ hLow]; exact hmarks j,
      hj.trans (by linarith)⟩

theorem addScreeningPotential_on_bad_patch {Test : Type*} {support : Test → Set X}
    {unit : Test → Prop} {form : Test → ℝ} {r width δ : ℝ} (hwidth : 0 ≤ width)
    (hδ : 0 < δ) (centres : Fin n → X) (marks : Fin n → ℝ) (hmarks : ∀ j, marks j ≤ 1)
    (hBound : BddBelow (range form)) {y x : X} {v : Test} (hu : unit v)
    (hSupport : support v ⊆ Metric.closedBall y (width / 8)) (hBad : form v < 4 * δ)
    (hx : x ∈ Metric.closedBall y (width / 8)) :
    addScreeningPotential r width δ centres marks (localRayleighInf support unit form width) x =
      2 * r⁻¹ ^ 2 := by
  classical
  unfold addScreeningPotential
  exact if_pos (bad_patch_covered hwidth hδ centres marks hmarks hBound hu hSupport hBad hx)

end Geometry

/-- The kernel error in the IMS identity for a nonlocal convolution
contains precisely the sum of squared cutoff differences. -/
theorem nonlocal_ims_factor {I X : Type*} (indices : Finset I) (χ : I → X → ℝ)
    {x y : X} (hx : ∑ j ∈ indices, χ j x ^ 2 = 1) (hy : ∑ j ∈ indices, χ j y ^ 2 = 1) :
    (∑ j ∈ indices, χ j x * χ j y) - 1 =
      -(1 / 2) * ∑ j ∈ indices, (χ j x - χ j y) ^ 2 := by
  have he : (∑ j ∈ indices, (χ j x - χ j y) ^ 2) =
      (∑ j ∈ indices, χ j x ^ 2) + (∑ j ∈ indices, χ j y ^ 2) -
        2 * ∑ j ∈ indices, χ j x * χ j y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he, hx, hy]
  ring

end FixedMass

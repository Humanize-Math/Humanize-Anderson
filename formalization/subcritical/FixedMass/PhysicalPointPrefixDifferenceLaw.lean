import FixedMass.PhysicalPointPrefixJointLaw

/-! A difference of centered point probes at two prefix scales has
the same law after simultaneously translating the endpoints. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem measureReal_centered_physicalPrefixPointDifference_translate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m B ε R θ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hθ : 0 < θ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (j : Bool → ℕ) (hj : ∀ i, j i ≤ n) (ρ : Bool → ℝ) (hρ : ∀ i, 0 < ρ i)
    (x y : UnitTorus) (a : ℝ) :
    let ξ := φ.sample W ε
    let U₀ := clampedScreeningInitial hB strength ε C ξ (φ.measurable_sample W ε)
    let μ := physicalScreeningProductLaw P L q
    let V (i : Bool) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2))
        ((physicalScreeningOnSchedulePrefix m hm U₀ q (hj i)).operator ω)
    let X (i : Bool) (u v : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      R^6*(physicalHeatSmoothedKernel hθ (V i ω) (u,v)).re
    let Y (u v : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      centeredKernelStatistic μ (X true u v) ω-centeredKernelStatistic μ (X false u v) ω
    μ.real {ω | a < |Y x y ω|} = μ.real {ω | a < |Y 0 (y-x) ω|} := by
  intro ξ U₀ μ V X Y
  let Z (u v : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) (i : Bool) :=
    physicalHeatSmoothedKernel hθ (V i ω) (u,v)
  have hZ (u v : UnitTorus) : Measurable (Z u v) := by
    apply measurable_pi_lambda
    intro i
    let S := physicalScreeningOnSchedulePrefix m hm U₀ q (hj i)
    exact (innerSL ℂ (physicalHeatVector hθ u)).measurable.comp
      (S.measurable_effectiveAction m ((ρ i)^2) hm (pow_pos (hρ i) 2) (physicalHeatVector hθ v)).fst
  have hLaw : μ.map (Z x y) = μ.map (Z 0 (y-x)) := by
    have h := law_physicalPrefixHeatPoint_translate hm hB hε φ W strength C L q j hj ρ
      (fun _ : Bool ↦ θ) hρ (fun _ ↦ hθ) (fun _ ↦ 0) (fun _ ↦ y-x) x
    simpa only [add_zero,add_sub_cancel,Z] using h
  let G (i : Bool) (z : Bool → ℂ) := R^6*(z i).re
  have hG (i : Bool) : Measurable (G i) :=
    (Complex.continuous_re.measurable.comp (measurable_pi_apply i)).const_mul _
  have hMean (i : Bool) : (∫ ω, X i x y ω ∂μ) = ∫ ω, X i 0 (y-x) ω ∂μ := by
    change (∫ ω, G i (Z x y ω) ∂μ) = ∫ ω, G i (Z 0 (y-x) ω) ∂μ
    rw [← integral_map (hZ x y).aemeasurable (hG i).aestronglyMeasurable,
      ← integral_map (hZ 0 (y-x)).aemeasurable (hG i).aestronglyMeasurable,hLaw]
  let c (i : Bool) := ∫ ω, X i 0 (y-x) ω ∂μ
  let E (z : Bool → ℂ) := (G true z-c true)-(G false z-c false)
  have hE : Measurable E := ((hG true).sub_const _).sub ((hG false).sub_const _)
  let A := {z : Bool → ℂ | a < |E z|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hE.abs
  have h := congrArg (fun μ : Measure (Bool → ℂ) ↦ μ.real A) hLaw
  simp only [Measure.real_def,Measure.map_apply (hZ x y) hA,Measure.map_apply (hZ 0 (y-x)) hA] at h
  simpa only [A,E,G,c,Z,preimage_setOf_eq,centeredKernelStatistic,Y,X,hMean true,hMean false,Measure.real_def] using h

end FixedMass

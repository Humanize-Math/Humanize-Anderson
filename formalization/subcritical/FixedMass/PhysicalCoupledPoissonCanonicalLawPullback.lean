import FixedMass.ScreeningSupplyLaw
import FixedMass.QuadraticTightnessTerminalApproximation

/-! The auxiliary schedules can be removed from the native strong-law
statement once their role in the physical comparison is complete. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonCanonicalLawPullback_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem canonicalNativeStrongLaw_of_measurePreserving_pullback
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ξ)
    {π : Ξ → Ω} (hπ : MeasurePreserving π (Q : Measure Ξ) (P : Measure Ω))
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ) :
    let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
    let V := W.pullback hπ
    let V' := W'.pullback hπ
    let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure Ξ) :=
      fun f g ↦ W.indepFun_evaluate_pullback W' hπ (hind f g)
    let M' := unitTorusCanonicalLawData Q m hm strength φ V V' hV
    letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
    PAM4D.ConvergesInLaw Q cutoffFilter
      (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp (M'.measurable_observed C ε))
      (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M'.measurable_limit) →
    PAM4D.ConvergesInLaw P cutoffFilter
      (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp (M.measurable_observed C ε))
      (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) := by
  intro M V V' hV M' hLaw
  letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
  letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
  have hObs (ε : ℝ) (hε : 0 < ε) : M'.observed C ε =ᵐ[(Q : Measure Ξ)] M.observed C ε ∘ π := by
    have hξ := φ.ae_sample_pullback W hπ hε
    have hEq (j : ℕ) : ∀ᵐ p ∂(Q : Measure Ξ),
        unitTorusJointCoordinates (M'.observed C ε p) j = unitTorusJointCoordinates (M.observed C ε (π p)) j := by
      filter_upwards [M'.observes_original C ε j,hπ.quasiMeasurePreserving.ae (M.observes_original C ε j),hξ]
        with p hp hp' hsample
      change φ.sample V ε p = φ.sample W ε (π p) at hsample
      change M'.coordinate (M'.observed C ε p) j = M.coordinate (M.observed C ε (π p)) j
      rw [hp,hp']
      change W.evaluate (unitTorusPhysicalProbe m hm j).noiseTest (π p) +
        normalizedMatrix m strength ε hm (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample V ε p))
          (unitTorusPhysicalProbe m hm j).test (unitTorusPhysicalProbe m hm j).test = _
      rw [hsample]
      rfl
    filter_upwards [ae_all_iff.2 hEq] with p hp
    exact injective_unitTorusJointCoordinates (funext hp)
  have hLimit : M'.limit =ᵐ[(Q : Measure Ξ)] M.limit ∘ π := by
    have hEq (j : ℕ) : ∀ᵐ p ∂(Q : Measure Ξ),
        unitTorusJointCoordinates (M'.limit p) j = unitTorusJointCoordinates (M.limit (π p)) j := by
      filter_upwards [M'.observes_limit j,hπ.quasiMeasurePreserving.ae (M.observes_limit j)] with p hp hp'
      change M'.coordinate (M'.limit p) j = M.coordinate (M.limit (π p)) j
      rw [hp,hp']
      rfl
    filter_upwards [ae_all_iff.2 hEq] with p hp
    exact injective_unitTorusJointCoordinates (funext hp)
  let Z (ε : ℝ) := unitTorusJointNativeStrongDistribution ∘ M.observed C ε
  let Y := unitTorusJointNativeStrongDistribution ∘ M.limit
  have hZ (ε : ℝ) : Measurable (Z ε) := continuous_unitTorusJointNativeStrongDistribution.measurable.comp (M.measurable_observed C ε)
  have hY : Measurable Y := continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit
  apply (PAM4D.convergesInLaw_pullback_iff hπ cutoffFilter hZ hY).mp
  have hL : Q.map (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M'.measurable_limit).aemeasurable =
      Q.map (hY.comp hπ.measurable).aemeasurable := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_congr (hLimit.mono fun _ eq ↦ congrArg unitTorusJointNativeStrongDistribution eq)
  unfold PAM4D.ConvergesInLaw at hLaw ⊢
  rw [hL] at hLaw
  apply hLaw.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_congr ((hObs ε hε).mono fun _ eq ↦ congrArg unitTorusJointNativeStrongDistribution eq)

end
end FixedMass

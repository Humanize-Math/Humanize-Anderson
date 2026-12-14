import FixedMass.RareCenteredPhysicalPairing
import FixedMass.RareRayleighRescaledSquare

/-! The inverse square used in the common weak subsequence agrees with
the centered real realization of the physical inverse square. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem unitConjugation_eq_of_rescaling_complexify
    (L : ℝ) [Fact (0 < L)] (u : UnitTorusL2) (v : TorusRealL2 L)
    (hu : rareTorusRescaling L u = rareTorusComplexify L v) :
    unitTorusL2Conjugation u = u := by
  let D := rareTorusDilation L
  let μ : Measure (PAMTorus L) := volume
  let ν : Measure UnitTorus := volume
  let k := L⁻¹^2
  have hk : 0 < k := pow_pos (inv_pos.mpr (Fact.out : 0 < L)) 2
  have hD : ∀ᵐ y ∂μ, (u (D y)).im = 0 := by
    filter_upwards [rareTorusRescaling_coe L u,Complex.ofRealCLM.coeFn_compLpL v] with y hy hv
    change (rareTorusRescaling L u) y = ((k:ℝ):ℂ)*u (D y) at hy
    change (rareTorusComplexify L v) y = (v y:ℂ) at hv
    rw [hu,hv] at hy
    have h := congrArg Complex.im hy
    rw [Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hk.ne'
  have hSet : MeasurableSet {y : UnitTorus | (u y).im = 0} :=
    measurableSet_eq_fun (Complex.continuous_im.measurable.comp (Lp.stronglyMeasurable u).measurable) measurable_const
  have hMP := rareTorusDilation_measurePreserving L
  have hU₀ : ∀ᵐ y ∂(ENNReal.ofReal (L^4) • ν), (u y).im = 0 := by
    rw [← hMP.map_eq]
    exact (ae_map_iff hMP.measurable.aemeasurable hSet).2 hD
  have hU : ∀ᵐ y ∂ν, (u y).im = 0 :=
    (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (pow_pos (Fact.out : 0 < L) 4)).ne').1 hU₀
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe u,hU] with y hy hUy
  rw [hy]
  apply Complex.ext
  · rw [Complex.conj_re]
  · rw [Complex.conj_im,hUy,neg_zero]

private theorem rareTransport_scaled_real_on_complexify (L : ℝ) [Fact (0 < L)]
    (A : UnitTorusOperator) (hA : ∀ u, unitTorusL2Conjugation (A u) = A (unitTorusL2Conjugation u))
    (c : ℝ) (v : TorusRealL2 L) :
    let B := ((c:ℂ) • rareTransportOperator L A)
    rareTorusComplexify L (rareRealOperator B v) = B (rareTorusComplexify L v) := by
  intro B
  obtain ⟨u,hu⟩ := (rareTorusRescaling L).surjective (rareTorusComplexify L v)
  have hReal := unitConjugation_eq_of_rescaling_complexify L u v hu
  let z := (c:ℂ) • A u
  have hz : unitTorusL2Conjugation z = z := by
    rw [show z = (c:ℂ) • A u from rfl,unitTorusL2Conjugation_smul,Complex.conj_ofReal,hA,hReal]
  have hB : B (rareTorusComplexify L v) = rareTorusRescaling L z := by
    rw [← hu]
    simp only [B,z,ContinuousLinearMap.smul_apply,rareTransportOperator_apply,map_smul]
  change rareTorusComplexify L (Complex.reCLM.compLpL 2 _ (B (rareTorusComplexify L v))) = _
  rw [hB,rareRescaledRealPart_complexify L z hz]

set_option maxRecDepth 3000 in
theorem rareCenteredRealize_scaled_screenedInverse_square (L : ℝ) [Fact (0 < L)]
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator)
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f)) :
    let B := rareScaledScreenedInverse L m τ hm hτ U
    rareCenteredRealize (B*B) = rareCenteredRealize B * rareCenteredRealize B := by
  intro B
  let R := screenedInverse m τ hm hτ U
  have hR (f : UnitTorusL2) : unitTorusL2Conjugation (R f) = R (unitTorusL2Conjugation f) := by
    have h := screenedInverse_eq_cutoff_add_effective hm hτ hInv
    change R = _ at h
    rw [h]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,map_add,
      cutoffGreen_conjugation_commutes hm hτ,effectivePotential_conjugation_commutes hm hτ hInv hU]
  have hB (v : TorusRealL2 L) : rareTorusComplexify L (rareRealOperator B v) = B (rareTorusComplexify L v) :=
    rareTransport_scaled_real_on_complexify L R hR (L^2) v
  have hSquare : rareRealOperator (B*B) = rareRealOperator B * rareRealOperator B := by
    apply ContinuousLinearMap.ext
    intro v
    let C := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
    change C (B (B (rareTorusComplexify L v))) = C (B (rareTorusComplexify L (rareRealOperator B v)))
    rw [hB]
  change centeredTorusOperator (rareRealOperator (B*B)) =
    centeredTorusOperator (rareRealOperator B) * centeredTorusOperator (rareRealOperator B)
  rw [hSquare,centeredTorusOperator_mul]

end FixedMass

import FixedMass.RareMarkedReality
import FixedMass.RareSpatialDilation
import FixedMass.RareHeatOrder

/-! Real spatial representatives of the actual transported marked
fields on every expanding torus. -/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareTorusRescaling_conjugation_coe (L : ℝ) [Fact (0 < L)] (u : UnitTorusL2) :
    ⇑(rareTorusRescaling L (unitTorusL2Conjugation u)) =ᵐ[(volume : Measure (PAMTorus L))]
      fun z => conj (rareTorusRescaling L u z) := by
  have hD := rareTorusDilation_measurePreserving L
  have hDQ : Measure.QuasiMeasurePreserving (rareTorusDilation L) (volume : Measure (PAMTorus L)) volume := by
    refine ⟨hD.measurable,?_⟩
    rw [hD.map_eq]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [rareTorusRescaling_coe L u,rareTorusRescaling_coe L (unitTorusL2Conjugation u),
    hDQ.ae (unitTorusL2Conjugation_coe u)] with x hu hj hJ
  change rareTorusRescaling L (unitTorusL2Conjugation u) x = conj (rareTorusRescaling L u x)
  change unitTorusL2Conjugation u (rareTorusDilation L x) = conj (u (rareTorusDilation L x)) at hJ
  rw [hu,hj,hJ,map_mul,Complex.conj_ofReal]

theorem rareTransportOperator_real_apply (L : ℝ) [Fact (0 < L)]
    (A : UnitTorusOperator)
    (hA : ∀ u, unitTorusL2Conjugation (A u) = A (unitTorusL2Conjugation u)) (f : TorusRealL2 L) :
    rareTorusComplexify L (rareRealOperator (rareTransportOperator L A) f) =
      rareTransportOperator L A (rareTorusComplexify L f) := by
  let S := rareTorusRescaling L
  let v := S.symm (rareTorusComplexify L f)
  have hv : S v = rareTorusComplexify L f := S.apply_symm_apply _
  have hF : ⇑(S v) =ᵐ[(volume : Measure (PAMTorus L))] fun x => (f x : ℂ) := by
    rw [hv]
    exact Complex.ofRealCLM.coeFn_compLpL f
  have hvJ : unitTorusL2Conjugation v = v := by
    apply S.injective
    apply Lp.ext
    filter_upwards [rareTorusRescaling_conjugation_coe L v,hF] with x hx hV
    exact hx.trans (by rw [hV,Complex.conj_ofReal])
  have hAw : S (A v) = rareTransportOperator L A (rareTorusComplexify L f) := by
    rw [← rareTransportOperator_apply,show rareTorusRescaling L v = _ from hv]
  have hOut : ∀ᵐ x ∂(volume : Measure (PAMTorus L)),
      S (A v) x = conj (S (A v) x) := by
    have h := rareTorusRescaling_conjugation_coe L (A v)
    rw [hA,hvJ] at h
    exact h
  have hRe : ⇑(rareRealOperator (rareTransportOperator L A) f) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => (S (A v) x).re := by
    rw [hAw]
    exact Complex.reCLM.coeFn_compLpL _
  rw [← hAw]
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (rareRealOperator (rareTransportOperator L A) f),
    hRe,hOut] with x hx hr hO
  change rareTorusComplexify L (rareRealOperator (rareTransportOperator L A) f) x = S (A v) x
  change rareTorusComplexify L (rareRealOperator (rareTransportOperator L A) f) x =
    (rareRealOperator (rareTransportOperator L A) f x : ℂ) at hx
  rw [hx,hr]
  apply Complex.ext
  · simp
  · have hI := congrArg Complex.im hO
    simp only [Complex.conj_im] at hI
    simpa only [Complex.ofReal_im] using (show (0 : ℝ) = (S (A v) x).im by linarith only [hI])

end FixedMass

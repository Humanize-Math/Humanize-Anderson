import FixedMass.RareMarkedChartDomain
import FixedMass.RareSmoothApproximation

/-! Identification of the fixed real (L^2) test with its smooth
periodization and with the contractive centered restriction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareCenteredComplexRestrictionCLM (L : ℝ) [Fact (0 < L)] :
    EuclideanRealL2 →L[ℝ] PhysicalTorusL2 L :=
  rareTorusComplexify L ∘L (centeredTorusL2Embedding L).toContinuousLinearMap.adjoint

theorem rareCenteredComplexRestrictionCLM_apply (L : ℝ) [Fact (0 < L)] (u : EuclideanRealL2) :
    rareCenteredComplexRestrictionCLM L u = rareCenteredComplexRestriction L u := by
  change rareTorusComplexify L ((centeredTorusL2Embedding L).toContinuousLinearMap.adjoint u) =
    rareTorusComplexify L (rareCenteredTorusRestriction L u)
  rw [rareCenteredTorusRestriction_eq_adjoint]

theorem rareCenteredComplexRestrictionCLM_norm_le (L : ℝ) [Fact (0 < L)] :
    ‖rareCenteredComplexRestrictionCLM L‖ ≤ 1 := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  have hE : ‖E‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact ((centeredTorusL2Embedding L).norm_map f).le
  have hE' : ‖E.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hE
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖rareTorusComplexify L (E.adjoint u)‖ ≤ 1*‖u‖
  rw [rareTorusComplexify_norm]
  exact (E.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE' (norm_nonneg _))

theorem rareCenteredComplexRestriction_coe (L : ℝ) [Fact (0 < L)] (u : EuclideanRealL2) :
    ⇑(rareCenteredComplexRestriction L u) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => (u (rareCenteredRepresentative L x) : ℂ) := by
  let v := rareCenteredTorusRestriction L u
  have hV : ⇑(rareTorusComplexify L v) =ᵐ[(volume : Measure (PAMTorus L))] fun x => (v x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL v
  exact hV.trans ((rareCenteredTorusRestriction_coe L u).mono fun _ hz => congrArg Complex.ofReal hz)

theorem rareCenteredComplexRestriction_smooth (L : ℝ) [Fact (0 < L)] {f : Coordinates 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport (fun x => (f x : ℂ)) ⊆ rareCenteredOpenCell L) :
    let u : EuclideanRealL2 := (hf.continuous.memLp_of_hasCompactSupport hFc).toLp f
    let F := rareCenteredSmoothPeriodization L (Complex.ofRealCLM.contDiff.comp hf)
      (hFc.comp_left Complex.ofReal_zero) hSupp
    rareCenteredComplexRestriction L u = torusInitialDataL2 F := by
  intro u F
  have hu : ⇑u =ᵐ[(volume : Measure (Coordinates 4))] f := MemLp.coeFn_toLp _
  have hp := rareCenteredRepresentative_measurePreserving L
  have hq : Measure.QuasiMeasurePreserving (rareCenteredRepresentative L) (volume : Measure (PAMTorus L))
      (volume : Measure (Coordinates 4)) := by
    refine ⟨hp.measurable,?_⟩
    rw [hp.map_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hF : ⇑(torusInitialDataL2 F) =ᵐ[(volume : Measure (PAMTorus L))] F :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume F
  apply Lp.ext
  filter_upwards [rareCenteredComplexRestriction_coe L u,hF,hq.ae hu] with x hx hF' hy
  rw [hx,hF']
  exact congrArg Complex.ofReal hy

end FixedMass

import Critical.OriginExpansion
import Critical.LoopNoise
import FixedMass.PhysicalInitialLinearNoise
import PAM4D.TorusNumericalPositivity

/-! The first two terms of the response are continuous forms on
the actual sampled noise. The first is independent of the test mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Gaussian
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Origin Trajectory.Body TwoLoop.Physical TwoLoop.Return Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)

def linear (k : I) := (obs k).comp (multiplication.comp retain)
def planeWave (k : I) : Field →L[ℝ] UnitTorusL2 :=
  ((ContinuousLinearMap.apply ℂ UnitTorusL2 (e k)).restrictScalars ℝ).comp
    (multiplication.comp retain)
def bilinear (k : I) : Field →L[ℝ] Field →L[ℝ] ℝ :=
  letI : InnerProductSpace ℝ UnitTorusL2 := InnerProductSpace.complexToReal
  (innerSL ℝ (E := UnitTorusL2)).bilinearComp (planeWave k)
    (((a.a.shortGreen a.s).restrictScalars ℝ).comp (planeWave k))

theorem bilinear_eq (k : I) (f g : Field) :
    bilinear a k f g =
      (⟪multiplication (retain f) (e k),a.a.shortGreen a.s (multiplication (retain g) (e k))⟫_ℂ).re := by
  exact real_inner_eq_re_inner ℂ (multiplication (retain f) (e k))
    (a.a.shortGreen a.s (multiplication (retain g) (e k)))

theorem mixed_eq (k : I) (f d : Field) :
    mixedAt a (-multiplication (retain f)) (-multiplication (retain d)) k =
      bilinear a k d f + bilinear a k f d := by
  rw [bilinear_eq,bilinear_eq,mixedAt,potentialCross]
  simp only [ContinuousLinearMap.neg_apply,map_neg,neg_neg,inner_neg_left,
    inner_neg_right]
  congr 1
  change (⟪torusMultiplication (retain d) _,e k⟫_ℂ).re = _
  rw [← torusMultiplication_symmetric (retain d) (fun x => by
    rw [retain_apply,Complex.conj_ofReal]),a.a.sym_short]
  rfl

theorem retain_sample (z : Ω) : retain (φ.sample W i.ε z) = φ.sample W i.ε z := by
  refine ContinuousMap.ext fun x => ?_
  rw [retain_apply]
  exact Complex.ext rfl (by rw [Complex.ofReal_im,φ.sample_real])

theorem square_sample :
    Integrable (fun z => ‖φ.sample W i.ε z‖^2) μ := by
  refine (φ.integrable_one_add_sample_norm_pow W i.positive 2).mono'
    (((φ.measurable_sample W i.ε).norm.pow_const _).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _

theorem linear_sample (k : I) :
    let F z := linear k (φ.sample W i.ε z)
    Integrable F μ ∧ (∫ z, F z ∂μ) = 0 := by
  intro F
  have he (z) : F z = (Outer.ξ φ W i 0 z).re := by
    change obs k (multiplication (retain (φ.sample W i.ε z))) = _
    rw [retain_sample]
    change (⟪e k,torusMultiplication (φ.sample W i.ε z) (e k)⟫_ℂ).re = _
    rw [Outer.ξ_entry,sub_self]
  have hw : F =ᵐ[μ] W.evaluate (averaged φ 0 i.positive false) := by
    filter_upwards [Outer.noise_component φ W i 0 false] with z hz
    rw [he]
    exact hz
  let v := averaged φ 0 i.positive false
  refine ⟨?_,?_⟩
  · have hs : Integrable (fun z => ‖W.evaluate v z‖^2) μ := by
      simpa only [Real.norm_eq_abs] using W.integrable_even_abs v 1
    exact ((memLp_two_iff_integrable_sq_norm (W.measurable_evaluate v).aestronglyMeasurable).mpr
      hs).integrable (by norm_num) |>.congr hw.symm
  rw [integral_congr_ae hw]
  simpa only [Finset.prod_empty,mul_one,Finset.sum_empty] using
    W.integral_marked_product v (fun _ : Fin 1 => v) ∅

theorem plane_sum (u : UnitTorusL2) :
    HasSum (fun k : I => shortAt a k * ‖⟪e k,u⟫_ℂ‖^2)
      (⟪u,a.a.shortGreen a.s u⟫_ℂ).re := by
  let E := torusOperatorFourierBasis 1
  refine (Complex.reCLM.hasSum (E.hasSum_inner_mul_inner u (a.a.shortGreen a.s u))).congr_fun ?_
  intro k
  change _ = (⟪u,E k⟫_ℂ * ⟪E k,a.a.shortGreen a.s u⟫_ℂ).re
  rw [← inner_conj_symm u,← E.repr_apply_apply,← E.repr_apply_apply]
  have hb : E.repr (a.a.shortGreen a.s u) k = (shortAt a k:ℂ) * E.repr u k := by
    rw [RealAxis.HeatSymbol.shortGreen,torusFourierMultiplier_repr]
    rfl
  rw [hb,mul_comm _ (E.repr u k),← mul_assoc,mul_comm _ (E.repr u k),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
  rw [HilbertBasis.repr_apply_apply,show E k = e k from torusOperatorFourierBasis_apply _]

end Critical.Shield.Method.Vary.Gauge.Gaussian

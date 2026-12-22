import Critical.StayZ
import Critical.StayStationary

/-! Quadratic Fourier coefficient before centering. The partial sums
have one deterministic majorant for the fixed cutoff, with no bound
on their number of modes. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g : ℝ} (a : Source Q d S) (k l : Grid 4)

def coeff (l k : Grid 4) (x : Ω) :=
  ⟪torusOperatorMode 1 l,a.W x (torusOperatorMode 1 k)⟫_ℂ

def pair (j : Grid 4) (x : Ω) := a.coeff l j x * a.coeff j k x

def quad (g : ℝ) (x : Ω) :=
  ⟪torusOperatorMode 1 l,a.W x (a.p₁ g k x)⟫_ℂ

theorem coeff_meas : Measurable (a.coeff l k) :=
  (show Continuous (fun v : UnitTorusL2 => ⟪torusOperatorMode 1 l,v⟫_ℂ) by fun_prop).measurable.comp
    (a.W_apply measurable_const)

theorem coeff_le (x : Ω) : ‖a.coeff l k x‖ ≤ ‖a.W x‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] using
    (a.W x).le_opNorm (torusOperatorMode 1 k)

theorem pair_meas (j : Grid 4) : Measurable (a.pair k l j) :=
  (a.coeff_meas j l).mul (a.coeff_meas k j)

theorem pair_bound (j : Grid 4) (x : Ω) : ‖a.pair k l j x‖ ≤ ‖a.W x‖^2 := by
  rw [pair,norm_mul,sq]
  exact mul_le_mul (a.coeff_le j l x) (a.coeff_le k j x) (norm_nonneg _) (norm_nonneg _)

theorem quad_series (hg : 0 < g) (hs : 0 < S) (x : Ω) :
    HasSum (fun j => (greenSymbol a.G S g j : ℂ)*a.pair k l j x) (a.quad k l g x) := by
  let e := (torusOperatorFourierBasis 1).repr
  let v := a.W x (torusOperatorMode 1 l)
  have he : a.quad k l g x = ⟪e v,e (a.p₁ g k x)⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map,quad,← a.symmetric]
  rw [he]
  apply (lp.hasSum_inner _ _).congr_fun
  intro j
  change _ = ⟪e v j,e (a.p₁ g k x) j⟫_ℂ
  simp only [e,v,p₁,a.kernel_repr hg hs, pair,coeff, HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply, RCLike.inner_apply]
  rw [inner_conj_symm,a.symmetric x]
  ring

private theorem finite_energy (v : UnitTorusL2) (t : Finset (Grid 4)) :
    ∑ j ∈ t, ‖(torusOperatorFourierBasis 1).repr v j‖^2 ≤ ‖v‖^2 := by
  have he : HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr v k‖^2)
      (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) ((torusOperatorFourierBasis 1).repr v)
  exact (he.summable.sum_le_tsum t (fun j _ => sq_nonneg _)).trans_eq he.tsum_eq

theorem partial_bound (hg : 0 < g) (hs : 0 < S) (x : Ω) (t : Finset (Grid 4)) :
    ‖∑ j ∈ t, (greenSymbol a.G S g j : ℂ)*a.pair k l j x‖ ≤
      ‖a.W x (torusOperatorMode 1 l)‖^2 + ‖a.p₁ g k x‖^2 := by
  refine (norm_sum_le _ _).trans (le_trans ?_
    (add_le_add (finite_energy _ t) (finite_energy _ t)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [p₁,a.kernel_repr hg hs,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,pair,coeff,coeff,← a.symmetric x (torusOperatorMode 1 l),
    norm_mul,norm_mul,mul_left_comm,norm_inner_symm (a.W x (torusOperatorMode 1 l))
      (torusOperatorMode 1 j),norm_mul]
  nlinarith [sq_nonneg (‖⟪torusOperatorMode 1 j,a.W x (torusOperatorMode 1 l)⟫_ℂ‖ -
    ‖(greenSymbol a.G S g j:ℂ)‖*‖⟪torusOperatorMode 1 j,a.W x (torusOperatorMode 1 k)⟫_ℂ‖)]

end Critical.Stay.Source

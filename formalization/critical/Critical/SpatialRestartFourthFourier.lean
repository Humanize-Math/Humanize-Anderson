import Critical.SpatialRestartFourthLaw

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticFourierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

def l2 (f : Field) : UV := ContinuousMap.toLp (E := ℂ) 2 ν ℂ f

theorem l2_ae (f : Field) : ⇑(l2 f) =ᵐ[ν] f :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) ν f

def coef (f : Field) (k : Grid 4) := (torusOperatorFourierBasis 1).repr (l2 f) k

theorem coef_ext (he : ∀ k, coef f k = coef g k) : f = g := by
  apply ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) ν
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  exact he k

theorem coef_eval (f : Field) (k : Grid 4) :
    coef f k = ∫ x, conj (torusOperatorModeFn 1 k x) * f x := by
  rw [coef,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2_ae f, torusOperatorMode_coe (L := 1) k] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]

theorem coef_shift (z : UnitTorus) (f : Field) (k : Grid 4) :
    coef (translate z f) k = conj (torusOperatorModeFn 1 k z) * coef f k := by
  rw [coef_eval,coef_eval]
  conv_rhs =>
    rw [← integral_add_right_eq_self (μ := ν)
      (fun x => conj (torusOperatorModeFn 1 k x) * f x) (-z),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have h := torusOperatorModeFn_unit_add k z (x-z)
  rw [add_sub_cancel] at h
  change conj (torusOperatorModeFn 1 k x) * f (x-z) = _
  simp only [h,map_mul,mul_assoc,sub_eq_add_neg]

theorem coef_average (μ : Law) (f : Field) (k : Grid 4) :
    coef (average μ f) k = phi μ k * coef f k := by
  have hc : Continuous (fun x => conj (torusOperatorModeFn 1 k x)) :=
    Complex.continuous_conj.comp (continuous_unitTorusOperatorModeFn _)
  let F (x z : UnitTorus) := conj (torusOperatorModeFn 1 k x) * f (x-z)
  have hc' : Continuous (Function.uncurry F) :=
    (hc.comp continuous_fst).mul (f.continuous.comp (continuous_fst.sub continuous_snd))
  have hi := hc'.integrable_of_hasCompactSupport
    (μ:= (ν).prod μ) (HasCompactSupport.of_compactSpace _)
  rw [coef_eval,phi,← integral_mul_const]
  simp_rw [avg, ← integral_const_mul]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (.of_forall fun z =>
    (coef_eval (translate z f) k).symm.trans (coef_shift z f k))

theorem coef_push (p : Heat) (f : Field) (k : Grid 4) :
    coef (p.push f) k = (p.rate:ℂ) * phi p.law k * coef f k := by
  rw [Heat.push, mul_assoc, ←coef_average, coef_eval, coef_eval,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.smul_apply,Complex.real_smul,mul_left_comm]

end Critical.Shield.Spatial.Quartic

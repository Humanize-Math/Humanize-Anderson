import Critical.AnnulusPointFree
import Critical.TransitPointReplay


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularPointMoveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2


theorem carry_projected (h : a.a = b.a) (hG : matrixCube G (1/8))
    (ha : a.a.ω = matrixSymbol G) (hf : f = released G b.S T) (u : H) (k : I) :
    (torusOperatorFourierBasis 1).repr (carry a b (projected T) u) k =
      (dressed G a.S f k : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  have hp : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have h₀ := cutoffGreenSymbol_pos b.positive hp
  have h₁ := b.base_pos
  unfold Contact.base at h₁
  rw [carry,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,bridge_repr a b h,
    projected,torusFourierMultiplier_repr,bridge_repr a b h]
  have he : (b.base/a.base)^2 * ratio a b k * raw T k * ratio a b k = dressed G a.S f k := by
    rw [dressed,hf,released,window,ratio,ha,Contact.base,Contact.base]
    field_simp
    ring
  rw [← he]
  push_cast
  ring

theorem change_price (h : a.a = b.a) (hG : matrixCube G (1/8))
    (ha : a.a.ω = matrixSymbol G) (ht : a.S ≤ 1) {U : Op} {g : I → ℝ}
    (hf : f = released G b.S T) (hg : g = released G a.S U) (hv : Fourth.Estimate (g-f) R)
    (x : UnitTorus × UnitTorus) :
    ‖report a.positive (projected U - carry a b (projected T)) x‖ ≤
      charge * (|a.S*(g 0-f 0)| + ‖project (g-f)‖ + Fourth.limit a.S (g-f)) := by
  let c (k : I) := (dressed G a.S (g-f) k:ℂ)
  have hc : 0 ≤ 32/a.S * (|a.S*(g 0-f 0)| + ‖project (g-f)‖ + Fourth.limit a.S (g-f)) :=
    mul_nonneg (div_nonneg (by norm_num) a.positive.le)
      (add_nonneg (by positivity) (Fourth.limit_nonnegative a.positive.le _))
  have hs (k : I) : ‖c k‖ ≤ 32/a.S * (|a.S*(g 0-f 0)| + ‖project (g-f)‖ + Fourth.limit a.S (g-f)) := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact dressed_price hG a.positive ht hv k
  have hem : projected U - carry a b (projected T) = torusFourierMultiplier c hc hs := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,carry_projected a b h hG ha hf,
      projected,torusFourierMultiplier_repr,torusFourierMultiplier_repr]
    have he : dressed G a.S g k = raw U k := by rw [hg,cancel hG a.positive]
    rw [← he]
    unfold c dressed
    rw [Pi.sub_apply]
    push_cast
    ring
  obtain ⟨hb,he⟩ := report_bound.choose_spec
  rw [hem,charge,mul_assoc (4:ℝ)]
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hb
    (by norm_num : (0:ℝ) ≤ 32)) (add_nonneg (by positivity)
      (Fourth.limit_nonnegative a.positive.le _))) (by norm_num : (1:ℝ) ≤ 4))
  refine (he a.positive ht _ x).trans ((mul_le_mul_of_nonneg_left
    (torusFourierMultiplier_norm_le c hc hs) (mul_nonneg hb a.positive.le)).trans_eq ?_)
  have := a.positive
  field_simp
  ring

end Critical.Tangent.Reading



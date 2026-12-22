import Critical.TangentFlowSpacePairBands
import Critical.AnnulusContact

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance tangentSpacePairPrice : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (z : Z) (E : Set Z) (v : State) (M : Z → Op)



variable (U : Z → Op) (c : ℝ)


theorem price_diagonal (k : I) (hu : a.S ≤ 1) :
    a.S/shortAt a k ≤ 2*(1+a.S*frequency k) := by
  have hp := a.a.pos k
  have hK := cutoffGreenSymbol_pos a.positive hp
  have hr : 1/cutoffGreenSymbol a.S (a.a.ω k) = a.a.ω k + correctionSymbol a.S (a.a.ω k) := by
    rw [div_eq_iff hK.ne',mul_comm,cutoffGreenSymbol_mul_regularized a.positive hp]
  change a.S/cutoffGreenSymbol a.S (a.a.ω k) ≤ _
  rw [div_eq_mul_inv,← one_div (cutoffGreenSymbol _ _),hr]
  refine (mul_le_mul_of_nonneg_left (add_le_add (a.a.upper k)
    (correctionSymbol_le_inv_time a.positive hp)) a.positive.le).trans ?_
  rw [mul_add,mul_inv_cancel₀ a.positive.ne']
  linarith only [hu]

theorem observable_norm (k : I) (hu : a.S ≤ 1) (D : Op) :
    ‖observable a k k (MotionData.sandwich (a.G z) D)‖ ≤
      (4/δ^2*Cubic.spread a.S k k)*‖D‖ := by
  have hh := a.base_pos
  have hs := short_pos a k
  have ht := a.positive
  have hd := a.pos
  have hm : ‖e k‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hx : ‖a.G z‖ ≤ a.S/δ := (Lens.Annular.model a).upper z
  change ‖(a.base^2/(shortAt a k*shortAt a k)) •
    ⟪e k,recoil a (-(a.G z*D*a.G z)) (e k)⟫_ℂ‖ ≤ _
  rw [recoil,ContinuousLinearMap.smul_apply,inner_smul_right,_root_.norm_smul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ a.base^2/(shortAt a k*shortAt a k)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (a.base^2)⁻¹)]
  have he : ‖⟪e k,(-(a.G z*D*a.G z)) (e k)⟫_ℂ‖ ≤ (a.S/δ*‖D‖)*(a.S/δ) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hm,one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hm,mul_one,norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) hx (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (a.base^2)⁻¹)) (by positivity)).trans ?_
  have h' := pow_le_pow_left₀ (div_nonneg ht.le hs.le) (price_diagonal a k hu) 2
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h' (sq_nonneg δ))
      (norm_nonneg D)) (le_of_eq ?_))
  · field_simp
    ring
  unfold Cubic.spread
  ring

end Critical.Shield.Method.Vary.Gauge.Shot

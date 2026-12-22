import Critical.TangentThirdComponents
import Critical.TangentThirdOutside

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdGuardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Crude bounds are only used on the exponentially small complement of the safe set. -/
structure Guard (a : Contact Z δ) (A : ℝ) : Prop where
  large : 256 ≤ A
  low : Real.exp (-3*A) ≤ a.S
  high : a.S ≤ 1
  field : ∀ z j, ‖a.field z (e j)‖ ≤ Real.exp (4*A)
  state : ∀ z i, ‖Outer.Residual.state a z (e i)‖ ≤ Real.exp A

variable {a} {A : ℝ}

theorem Guard.short (h : Guard a A) (j : I) :
    (shortAt a j)⁻¹ ≤ 2*Real.exp (3*A)*tollWeight a.S j := by
  have hs := a.positive
  have he : a.S⁻¹ ≤ Real.exp (3*A) := by
    simpa only [← Real.exp_neg,neg_mul,neg_neg] using inv_anti₀ (Real.exp_pos _) h.low
  have hh : (shortAt a j)⁻¹ = a.a.ω j + correctionSymbol a.S (a.a.ω j) :=
    inv_eq_of_mul_eq_one_right (cutoffGreenSymbol_mul_regularized hs (a.a.pos j))
  rw [hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (zero_le_one.trans (toll_one hs _)))
  refine (add_le_add (a.a.upper j) (correctionSymbol_le_inv_time hs (a.a.pos j))).trans ?_
  unfold tollWeight
  have hi := one_le_inv₀ hs |>.mpr h.high
  rw [mul_add,mul_one,← mul_assoc,mul_assoc (2:ℝ) (a.S⁻¹) a.S,inv_mul_cancel₀ hs.ne']
  linarith only [hi]

theorem Guard.mode (h : Guard a A) {M : Op} {H₀ : Hamiltonian}
    {s : I → ℝ} (hm : Multiplies a H₀ M s) (hM : ‖M‖ ≤ Real.exp A) (j : I) :
    |s j| ≤ 2*Real.exp (4*A)*tollWeight a.S j := by
  have hu := hm.symbol (e j) j
  rw [zero_add,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,inner_self_eq_norm_sq_to_K,
    (torusOperatorMode_orthonormal 1).norm_eq_one,RCLike.ofReal_one,one_pow,mul_one] at hu
  have hh : |s j*shortAt a j| ≤ Real.exp A := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,← hu]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    exact (M.le_of_opNorm_le hM _).trans_eq
      (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])
  rw [abs_mul,abs_of_pos (short_pos _ _)] at hh
  have he : Real.exp (4*A) = Real.exp A * Real.exp (3*A) := by
    rw [← Real.exp_add];congr 1;ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.short j)
    (Real.exp_pos A).le).trans_eq (by rw [he]; ring))
  exact (le_mul_inv_iff₀ (short_pos _ _)).mpr hh

theorem Guard.form (h : Guard a A) {H₀ : Hamiltonian} (h₀ : FormAt a t C H₀)
    (hc : C ≤ 256) (z : Z) (i j : I) :
    ‖responsePair a H₀ i j z‖ ≤ Real.exp (8*A)*tollWeight a.S j := by
  obtain ⟨M,s,hM,hj⟩ := h₀
  have hA := h.large
  have hh : ‖M‖ ≤ Real.exp A :=
    hj.bound.trans (hc.trans (by linarith only [hA,Real.add_one_le_exp A]))
  have hf := h.field z j
  have ht := toll_one a.positive j
  have he : 0 ≤ tollWeight a.S j := zero_le_one.trans ht
  have hg : Real.exp (4*A) ≤ Real.exp (5*A) :=
    Real.exp_le_exp.mpr (by linarith only [hA])
  rw [responsePair,show waveAt a z j = Shot.plane a j + correctionAt a z j from rfl,map_add,hM.plane,hM.correct,shifted_state]
  have hleft : ‖(s j:ℂ) • e j‖ ≤ 2*Real.exp (4*A)*tollWeight a.S j := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      (torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
    exact h.mode hM hh j
  have hright := (M.le_of_opNorm_le hh _).trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (h.state z i)
    ((norm_add_le _ _).trans (add_le_add hleft hright)) (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
  have he₁ : 2*Real.exp (4*A)*tollWeight a.S j + Real.exp A*Real.exp (4*A) ≤
      3*Real.exp (5*A)*tollWeight a.S j := by
    rw [← Real.exp_add,show A+4*A = 5*A by ring]
    linarith only [mul_le_mul_of_nonneg_right hg he,
      le_mul_of_one_le_right (Real.exp_pos (5*A)).le ht]
  refine (mul_le_mul_of_nonneg_left he₁ (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_comm (Real.exp A) (3:ℝ),mul_assoc (3:ℝ),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ he
  rw [show 8*A = 2*A+(A+5*A) by ring,Real.exp_add (2*A)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hA,Real.add_one_le_exp (2*A)] : 3 ≤ Real.exp (2*A))
    (Real.exp_pos _).le

end Critical.Shield.Method.Vary.Gauge.Shot

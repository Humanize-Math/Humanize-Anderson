import Critical.TangentThirdSinePlate
import Critical.ContactScalarVariance

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdOperatorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def responsePair (H₀ : Hamiltonian) (i j : I) (z : Z) :=
  ⟪(waveAt a z i : H),H₀ (waveAt a z j)⟫_ℂ

def plainPair (s : I → ℝ) (i j : I) := (s j : ℂ)*⟪e i,e j⟫_ℂ

def affinePair (s : I → ℝ) (i j : I) := s i*shortAt a i + s j*shortAt a j

structure Multiplies (H₀ : Hamiltonian) (M : Op) (s : I → ℝ) : Prop where
  plane : ∀ i, H₀ (Shot.plane a i) = (s i:ℂ) • e i
  correct : ∀ z j, H₀ (correctionAt a z j) = M (a.field z (e j))
  symbol : Translated M 0 (fun i => s i*shortAt a i)

variable {a} {H₀ : Hamiltonian} {M : Op} {s : I → ℝ}

theorem Multiplies.rewrite (h : Multiplies a H₀ M s) :
    responsePair a H₀ = amplified a.field (angle a M) (affinePair a s) (plainPair s) := by
  funext i j z
  have hh := h.symbol (a.field z (e j)) i
  rw [zero_add,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply] at hh
  have hg : ⟪(correctionAt a z i:H),e j⟫_ℂ = (shortAt a j:ℂ)*note a.field i j z := by
    change ⟪a.a.shortGreen a.s (a.field z (e i)),e j⟫_ℂ = _
    rw [a.a.sym_short,a.a.shortGreen_mode,inner_smul_right,a.field_symmetric]
    rfl
  have hc : note (angle a M) i j z =
      ⟪(correctionAt a z i:H),M (a.field z (e j))⟫_ℂ := by
    rw [correction_eq]
    exact angle_apply _ _ _ _
  rw [responsePair,waveAt,waveAt,map_add,h.plane,h.correct,Submodule.coe_add,plane_eq,
    inner_add_left,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,hg,hh,
    amplified,Pi.add_apply,Pi.add_apply,Pi.smul_apply,hc,affinePair,plainPair,
    Complex.real_smul,Complex.ofReal_add]
  unfold note
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem Multiplies.small (h : Multiplies a H₀ M s) (hb : ‖M‖ ≤ C) (i j : I) :
    |affinePair a s i j| ≤ 2*C := by
  have hh (i : I) : |s i*shortAt a i| ≤ C := by
    have hu := h.symbol (e i) i
    rw [zero_add,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      torusOperatorFourierBasis_apply,inner_self_eq_norm_sq_to_K,
      (torusOperatorMode_orthonormal 1).norm_eq_one,RCLike.ofReal_one,one_pow,mul_one] at hu
    rw [← Real.norm_eq_abs,← Complex.norm_real,← hu]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    exact (M.le_of_opNorm_le hb _).trans_eq
      (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])
  exact (abs_add_le _ _).trans ((add_le_add (hh i) (hh j)).trans_eq (two_mul _).symm)

end Critical.Shield.Method.Vary.Gauge.Shot

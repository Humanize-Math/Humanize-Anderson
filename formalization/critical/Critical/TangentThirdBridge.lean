import Critical.TangentThirdFixedApply

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdPrincipalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem shifted_state (z : Z) (i : I) :
    (waveAt a z i : H) = Outer.Residual.state a z (e i) := by
  rw [wave_formula,Outer.Residual.state,liftOp,Contact.bare,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.neg_apply,map_neg,sub_eq_add_neg]

/-- Strip both exterior Green factors, retaining the complex off-diagonal entries. -/
theorem remove_green (z : Z) (v : State) (M : Op) (i j : I) :
    (a.base^2/(shortAt a i*shortAt a j)) • ⟪e i,sandwich a z v M (e j)⟫_ℂ =
      -(responsePair a (kineticJet v) i j z + Outer.Residual.variation a M z (e i) (e j)) := by
  have hp := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  have hi := Complex.ofReal_ne_zero.mpr (short_pos a i).ne'
  have hj := Complex.ofReal_ne_zero.mpr (short_pos a j).ne'
  rw [sandwich,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right,← green_symm,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  change (a.base^2/(shortAt a i*shortAt a j)) • (((-(a.base^2)⁻¹ : ℝ):ℂ) * ⟪a.G z (e i),kineticJet v (lift a z (e j)) + M (a.G z (e j))⟫_ℂ) = _
  rw [lift_plane,green_plane,green_plane,map_smul,map_smul,← smul_add,
    inner_smul_left,Complex.conj_ofReal,inner_smul_right,inner_add_right,
    Complex.real_smul,responsePair,Outer.Residual.variation,← shifted_state,← shifted_state]
  push_cast
  field_simp
  ring

theorem variation_add (z : Z) (M N : Op) (i j : I) :
    Outer.Residual.variation a (M+N) z (e i) (e j) =
      Outer.Residual.variation a M z (e i) (e j) + Outer.Residual.variation a N z (e i) (e j) := by
  rw [Outer.Residual.variation,ContinuousLinearMap.add_apply,inner_add_right]
  rfl

theorem variation_scale (z : Z) (M : Op) (c : ℝ) (i j : I) :
    Outer.Residual.variation a (c • M) z (e i) (e j) =
      c • Outer.Residual.variation a M z (e i) (e j) := by
  rw [Outer.Residual.variation,ContinuousLinearMap.smul_apply,Complex.real_smul,Outer.Residual.variation,
    ← inner_smul_right]
  rfl

end Critical.Shield.Method.Vary.Gauge.Shot

import Critical.MeterTerminalPoints

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointReplayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


/-- Change from the earlier tested Hamiltonian b to the later a. -/
def increment : UnitTorusOperator :=
  (a.b.V z - b.b.V z) + (a.a.L a.s - b.a.L b.s)

def returned (f : UnitTorusL2) : UnitTorusL2 :=
  f - increment a b z (a.G z f)

theorem returned_lift (he : a.b.ref.D = b.b.ref.D) (f : UnitTorusL2) :
    lift b z (returned a b z f) = lift a z f := by
  have hh (u : UnitTorusDomain) :
      a.T z u - increment a b z u = b.T z u := by
    rw [Contact.T,Contact.T,RealAxis.HeatSymbol.screened_apply,
      RealAxis.HeatSymbol.screened_apply,Sample.apply,Sample.apply,he,increment]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
    abel
  have h₀ : a.T z (lift a z f) = f := (a.inverse z).apply_inverse f
  have h₁ := hh (lift a z f)
  rw [h₀,lift_eq] at h₁
  apply Subtype.ext
  rw [lift_eq,returned,h₁,(b.inverse z).inverse_apply]

theorem entry (v : State) (V : UnitTorusOperator) (f g : UnitTorusL2) :
    ((a.base^2:ℝ):ℂ)*⟪f,sandwich a z v V g⟫_ℂ =
      -⟪a.G z f,kineticJet v (lift a z g) + V (a.G z g)⟫_ℂ := by
  rw [sandwich,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,← green_symm,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,← mul_assoc,Complex.ofReal_neg,Complex.ofReal_inv,
    mul_neg,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos a.base_pos).ne'),
    neg_one_mul]
  rfl

/-- Bilinear form of (T:restartid), including the unbounded kinetic insertion. -/
theorem restart (he : a.b.ref.D = b.b.ref.D) (v : State) (V U : UnitTorusOperator)
    (f g : UnitTorusL2) :
    ((a.base^2:ℝ):ℂ)*⟪f,sandwich a z v V g⟫_ℂ =
      ((b.base^2:ℝ):ℂ)*⟪returned a b z f,sandwich b z v U (returned a b z g)⟫_ℂ -
      ⟪a.G z f,(V-U) (a.G z g)⟫_ℂ := by
  have hl (u : UnitTorusL2) : b.G z (returned a b z u) = a.G z u :=
    congrArg Subtype.val (returned_lift a b z he u)
  rw [entry,entry,returned_lift a b z he,hl,hl,ContinuousLinearMap.sub_apply,
    inner_add_right,inner_add_right,inner_sub_right]
  abel

end Gauge.Shot
end Critical.Shield.Method.Vary

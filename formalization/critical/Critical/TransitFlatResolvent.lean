import Critical.ResidualState
import Critical.ClockProfileModes

/-! Pair the insertion with the incoming and outgoing screened vectors.
Both contacts have the same heat symbol and the same radius. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance edgeMixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance edgeMixedSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} (a b : Contact Ω β)

private theorem paired_ring {α : Type*} [Ring α] {U V X Y : α}
    (h : X-Y = X*(V-U)*Y) :
    (-U+U*X*U)-(-V+V*Y*V) = -(1-U*X)*(U-V)*(1-Y*V) := by
  calc
    _ = -(U-V)+U*X*(U-V)+(U-V)*Y*V+U*(X-Y)*V := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem field_change (ha : a.a = b.a) (hs : a.s = b.s)
    (z : Ω) (f g : UnitTorusL2) :
    ⟪f,(a.field z - b.field z) g⟫_ℂ =
      -⟪(a.b.V z - b.b.V z) (state a z f), state b z g⟫_ℂ := by
  have hh := inverse_step (H := b.b.V z-a.b.V z) (a.inverse z) (b.inverse z) (fun u => by
    rw [a.screened_add,b.screened_add,ha,hs,ContinuousLinearMap.sub_apply]; abel)
  rw [Contact.field,Contact.field,paired_ring hh]
  simp only [state,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,
    inner_neg_left,inner_neg_right,map_sub,a.b.symm,b.b.symm,
    a.a.sym_screen a.s a.b a.G a.inverse]
  ring

end Critical.Trajectory.FirstContact.Outer.Residual

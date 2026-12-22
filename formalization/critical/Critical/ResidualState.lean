import Critical.ResidualFast
import Critical.ResidualSplit

/-! The two-sided resolvent difference on arbitrary L² vectors.
No regularity of an indicator of a cell is needed. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsStateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsStateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H₀" => UnitTorusL2
variable {M N : Op} {f g : H₀} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H₀} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}

open Readout

private theorem resolvent_ring {α : Type*} [Ring α] {U V X Y : α}
    (h : X-Y = X*(V-U)*Y) :
    (-U+U*X*U)-(-V+V*Y*V) = -(1-U*X)*(U-V)*(1-Y*V) := by
  calc
    _ = -(U-V)+U*X*(U-V)+(U-V)*Y*V+U*(X-Y)*V := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

def state (z : Ω) (f : H₀) := f-y.G z (y.b.V z f)

theorem resolvent_diff (z z' : Ω) (f g : H₀) :
    exactPair y f g z - exactPair y f g z' =
      -⟪(y.b.V z - y.b.V z') (state y z f), state y z' g⟫_ℂ := by
  have hh := inverse_step (H := y.b.V z'-y.b.V z) (y.inverse z) (y.inverse z') (fun u => by
    rw [y.screened_add,y.screened_add,ContinuousLinearMap.sub_apply];abel)
  rw [exactPair,exactPair,← inner_sub_right,← ContinuousLinearMap.sub_apply,Contact.field,
    Contact.field,resolvent_ring hh]
  simp only [state,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,
    inner_neg_left,inner_neg_right,map_sub,y.b.symm,y.a.sym_screen y.s y.b y.G y.inverse]
  ring

theorem state_bound (z : Ω) (ht : y.S=w^2) (_hw : 0 < w)
    (hu : y.S*‖y.b.V z‖ ≤ B) (hf : ‖f‖ ≤ 16*w^2) :
    ‖state y z f‖ ≤ 16*w^2*(1+B/δ) := by
  have hd := y.pos
  have hh : ‖y.b.V z f‖ ≤ 16*B :=
    ((y.b.V z).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans
      (by rw [ht] at hu;linarith only [hu]))
  have hg : ‖y.G z‖ ≤ w^2/δ := ht ▸ (y.solve z).choose_spec.2
  exact (norm_sub_le _ _).trans ((add_le_add hf
    ((y.G z).le_of_opNorm_le hg _ |>.trans
      (mul_le_mul_of_nonneg_left hh (by positivity)))).trans_eq (by ring))

end Residual

end Critical.Trajectory.FirstContact.Outer

import Critical.ResidualState

/-! A resolvent applied to the potential of a localized probe.
In heat units only the relative size of the potential occurs. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsFrameTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}


def statePrice (B δ : ℝ) := 16*(1+B/δ)

structure Frame (y : Contact Ω δ) (w B C κ : ℝ) : Prop where
  lower : 0 < w
  time : y.S=w^2
  cost : 0 ≤ B
  price : 0 ≤ C
  bound : ∀ z, y.S*‖y.b.V z‖ ≤ B
  travel : ∀ z, Travels (y.b.V z) w
  rapid : ∀ z {x} {f}, Inside f x (2*w) → ∀ R, 0 ≤ R →
    ‖y.G z f-cut x R (y.G z f)‖ ≤ w^2*C*Real.exp (-(κ*(R/w)))*‖f‖

variable {y}

theorem Frame.image (h : Frame y w B C κ) (z : Ω) (hf : Probe w x f) :
    ‖y.b.V z f‖ ≤ 16*B := by
  refine ((y.b.V z).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hf.size
    (norm_nonneg _)).trans ?_)
  have hh := h.bound z
  rw [h.time] at hh
  linarith only [hh]

theorem Frame.support (h : Frame y w B C κ) (z : Ω) (hf : Probe w x f) :
    Inside (y.b.V z f) x (2*w) := by
  rw [two_mul]
  exact h.travel z _ _ _ hf.inside

theorem Frame.outer (h : Frame y w B C κ) (z : Ω) (hf : Probe w x f) (R : ℝ) (hr : 0 ≤ R) :
    let v := y.G z (y.b.V z f)
    ‖v-cut x R v‖ ≤ w^2*C*Real.exp (-(κ*(R/w)))*(16*B) :=
  (h.rapid z (h.support z hf) R hr).trans
    (mul_le_mul_of_nonneg_left (h.image z hf) (by have := h.price;positivity))

theorem Frame.size (h : Frame y w B C κ) (z : Ω) (hf : Probe w x f) :
    ‖state y z f‖ ≤ w^2*statePrice B δ :=
  (state_bound y z h.time h.lower (h.bound z) hf.size).trans_eq (by unfold statePrice;ring)

theorem Frame.far (h : Frame y w B C κ) (z : Ω)
    (hf : Probe w x f) (hg : Probe w x' g) (hr : 8*w ≤ R) (hx : R ≤ dist x x') :
    ‖exactPair y f g z‖ ≤ toll w (256*B^2*C) κ R := by
  have hw := h.lower
  have hh := h.support z hf
  have hv := h.support z hg
  let v := y.G z (y.b.V z g)
  have he := hf.inside.disjoint hv (by linarith only [hr,hx,hw])
  have hd := hh.disjoint (cut_inside x' R v) (by linarith only [hr,hx,hw])
  have hi : exactPair y f g z = ⟪y.b.V z f,v-cut x' R v⟫_ℂ := by
    rw [inner_sub_right,hd,sub_zero,y.b.symm,exactPair,Contact.field,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      inner_add_right,inner_neg_right,he,neg_zero,zero_add]
  rw [hi]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (h.image z hf) (h.outer z hg R (by linarith only [hr,hw]))
    (norm_nonneg _) (by have := h.cost;positivity)).trans_eq ?_)
  unfold toll
  ring

end Residual

end Critical.Trajectory.FirstContact.Outer

import Critical.TransitArcShortJump

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShortCellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcShortCellSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

theorem ScaledMotion.second (h : ScaledMotion d d' t u J)
    (ht : 0 < t) (hu : 0 < u) (hs : u ≤ 1) (z : Ω) : ‖d'.V z‖ ≤ 2*(J/t) := by
  have he := h.slope z
  rw [abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu] at he
  have hf := norm_sub_le_norm_sub_add_norm_sub (d'.V z) (d.V z) 0
  rw [sub_zero,sub_zero] at hf
  rw [two_mul]
  exact hf.trans (add_le_add (he.trans (mul_le_of_le_one_left
    (div_nonneg h.positive ht.le) hs)) (h.base z))

structure ShortPrice (δ J Z H : ℝ) : Prop where
  jump : 4*J ≤ H
  main : 1+Z^2*(1/δ) ≤ H
  derivative : 1+Z^2*responsePrice δ J ≤ H

theorem short_cell (b : ReplayPair d d' G G' a L w t δ B X u)
    (b' : ReplayPair e e' G G' a L w t δ B X u)
    (v : ReplayRate δ B C κ) (k : ShortRadius w X C κ Z)
    (m : ScaledMotion d d' t u J) (m' : ScaledMotion e e' t u J) (h : ShortPrice δ J Z H)
    (hs : ∀ f, Inside f (p.center i) w → Inside (replayIncrement d e z f) (p.center i) (2*w))
    (hs' : ∀ f, Inside f (p.center i) w → Inside (replayIncrement d' e' z f) (p.center i) (2*w))
    (he : w^2 = t) :
    ShortCell p i d e d' e' a L t u H z := by
  have ht := b.safe.positive
  have hu := b.step
  have hh : u ≤ 1 := (b.small_step b.short).trans (by norm_num)
  have hc : 2*(J/t)+2*(J/t) ≤ H/w^2 := by
    rw [he]
    exact (le_of_eq (by ring : 2*(J/t)+2*(J/t) = 4*J/t)).trans
      (div_le_div_of_nonneg_right h.jump ht.le)
  have hd : J/t+J/t ≤ H/w^2 := by linarith only [hc,div_nonneg m.positive ht.le]
  refine ⟨b.short_slope v k m h.derivative z,b'.short_slope v k m' h.derivative z,
    (b'.short_values v k h.main z).1,(b.short_values v k h.main z).2,?_,?_,?_⟩
  · intro f hf
    exact ⟨hs f hf,(replayIncrement d e z).le_of_opNorm_le ((norm_sub_le _ _).trans
      ((add_le_add (m'.base z) (m.base z)).trans hd)) _⟩
  · intro f hf
    exact ⟨hs' f hf,(replayIncrement d' e' z).le_of_opNorm_le ((norm_sub_le _ _).trans
      ((add_le_add (m'.second ht hu hh z) (m.second ht hu hh z)).trans hc)) _⟩
  intro f hf
  constructor
  · rw [replayIncrementSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
    exact replay_inside_slope (hs' f hf) (hs f hf) _
  apply ContinuousLinearMap.le_of_opNorm_le
  rw [replayIncrementSlope_eq]
  exact (norm_sub_le _ _).trans ((add_le_add (m'.impulse z) (m.impulse z)).trans hd)

end Critical.LinearFlow.Meter

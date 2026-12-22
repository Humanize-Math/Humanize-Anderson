import Critical.TransitArcSideBase

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcRawBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcRawBoundSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

theorem raw_price_bound (hx : 1024 ≤ X) :
    replayPrice X ≤ X^6 := by
  obtain ⟨Y,hY,rfl⟩ := exists_nonneg_add_of_le hx
  unfold replayPrice drivenPrice replayCost replaySourcePrice
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem ReplayPair.raw_bound (b : ReplayPair d e G G' a 0 w t δ B X u)
    (hx : 1024 ≤ X) (ht : w^2 = t) (hi : 1/t ≤ X) (z : Ω) :
    ‖u⁻¹ • (reaction e t a z-reaction d t a z)‖ ≤ w^6*X^8 := by
  have hh := b.quotient_norm z
  rw [replayQuotient,smul_zero,add_zero,Complex.coe_smul] at hh
  have hm := hh.trans (mul_le_mul_of_nonneg_left (raw_price_bound hx) (sq_nonneg _))
  have hp := b.pos
  have ha : 1 ≤ w^2*X := by
    rw [ht]
    exact (div_le_iff₀' b.safe.positive).mp hi
  refine hm.trans ?_
  have h₀ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) ha)
    (show 0 ≤ w^2*X^6 by positivity)
  exact (mul_one _).symm.le.trans (h₀.trans_eq (by ring))

end Critical.LinearFlow.Meter

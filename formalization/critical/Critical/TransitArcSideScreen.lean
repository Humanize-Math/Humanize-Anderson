import Critical.TransitArcShortCell
import Critical.TransitArcSidePulse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcSideScreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcSideScreenSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

theorem ReplayPair.screen_norm (b : ReplayPair d d G G a L w t δ B X u) (z : Ω) :
    ‖replayQuotient d d a L t u z‖ ≤ w^2*responsePrice δ 0 := by
  have ht := b.safe.positive
  have hd := b.lower
  have he : replayQuotient d d a L t u z =
      -(reaction d t (a+u • L) z * (screenStep t a L u * reaction d t a z)) := by
    rw [replayQuotient,← screenStep_identity b.safe b.safe' z,← smul_neg,neg_sub]
  rw [he,norm_neg]
  refine (norm_mul_le _ _).trans ((mul_le_mul (b.safe'.solve z).2
    ((norm_mul_le _ _).trans (mul_le_mul
      (screenStep_bound ht b.small b.direction b.step
        ((b.small_step b.short).trans (by norm_num))) (b.safe.solve z).2
        (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans ?_)
  refine le_trans (b := t*responsePrice δ 0) ?_
    (mul_le_mul_of_nonneg_right b.time (by unfold responsePrice; positivity))
  unfold responsePrice
  field_simp
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [hd]) ht.le) (by positivity)

theorem ReplayPair.screen_read (b : ReplayPair d d G G a L w t δ B X u)
    (v : ReplayRate δ B C κ) (k : ShortRadius w X C κ Z)
    (hh : 1+Z^2*responsePrice δ 0 ≤ H) (hH : 0 ≤ H)
    (ht : w^2 = t) (p : Cover w) (i : Fin p.n) (z : Ω) :
    |replayRead p i d d a L t u z| ≤ 64*H := by
  refine short_read b.width b.unit b.safe.small hH ?_ ht
  refine short_unit b.width k.positive (replay_symmetric b.safe b.safe' z) (b.screen_norm z)
    (fun {_ _} hf => b.quotient_rapid v z hf) ?_ hh
  exact (mul_le_mul_of_nonneg_right (replay_fee_le b.large k.price) (Real.exp_pos _).le).trans k.tail

end Critical.LinearFlow.Meter

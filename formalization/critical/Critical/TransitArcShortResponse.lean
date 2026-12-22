import Critical.TransitArcShortScaled

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShortResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcShortResponseSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

structure ShortRadius (w X C κ Z : ℝ) : Prop where
  positive : 0 < Z
  price : C ≤ X
  tail : X^8*Real.exp (-(κ/2*Z)) ≤ w^2

namespace ReplayPair
variable (b : ReplayPair d e G G' a L w t δ B X u)
include b

theorem short_values (v : ReplayRate δ B C κ) (k : ShortRadius w X C κ Z)
    (hh : 1+Z^2*(1/δ) ≤ H) (z : Ω) :
    LocalUnit (reaction d t a z) y w H ∧
    LocalUnit (reaction e t (a+u • L) z) y w H := by
  have hh' : B ≤ B+B := le_add_of_nonneg_right v.allowance
  have ht : C*Real.exp (-(κ*Z)) ≤ w^2 := by
    refine le_trans (b := X^8*Real.exp (-(κ/2*Z))) ?_ k.tail
    exact mul_le_mul (k.price.trans b.fund) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self v.decay.le) k.positive.le)))
      (Real.exp_pos _).le (by positivity)
  have he : t/δ ≤ w^2*(1/δ) := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right b.time b.lower.le
  constructor
  · refine short_unit b.width k.positive (b.safe.symmetric z)
      ((b.safe.solve z).2.trans he) ?_ ht hh
    intro x f hf
    exact v.rate b.width b.unit b.pi b.time b.cube z b.kinetic
      (fun {_ _} g hg => Prepared.mono (b.first z) hh' g hg) (b.safe.relax b.relax) hf
  refine short_unit b.width k.positive (b.safe'.symmetric z)
    ((b.safe'.solve z).2.trans he) ?_ ht hh
  intro x f hf
  exact v.rate b.width b.unit b.pi b.time b.cube' z b.kinetic'
    (fun {_ _} g hg => Prepared.mono (b.last z) hh' g hg) (b.safe'.relax b.relax) hf

theorem short_slope (v : ReplayRate δ B C κ) (k : ShortRadius w X C κ Z)
    (m : ScaledMotion d e t u J) (hh : 1+Z^2*responsePrice δ J ≤ H) (z : Ω) :
    LocalUnit (replayQuotient d e a L t u z) y w H := by
  have hd := b.lower
  have hj := m.positive
  have he := (b.scaled_response m z).trans (mul_le_mul_of_nonneg_right b.time
    (by unfold responsePrice; positivity))
  refine short_unit b.width k.positive (replay_symmetric b.safe b.safe' z) he
    (fun {_ _} hf => b.quotient_rapid v z hf) ?_ hh
  exact (mul_le_mul_of_nonneg_right (replay_fee_le b.large k.price) (Real.exp_pos _).le).trans k.tail

end ReplayPair
end Critical.LinearFlow.Meter

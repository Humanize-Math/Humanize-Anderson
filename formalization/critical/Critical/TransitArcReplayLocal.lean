import Critical.TransitArcReplayTransport
import Critical.TransitArcReplayPrices

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayLocalSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

structure ReplayLocal (S T : Op) (y : UnitTorus) (w A F : ℝ) : Prop where
  left : ‖S‖ ≤ A
  right : ‖T‖ ≤ A
  first : Symmetric S
  last : Symmetric T
  near : ∀ f, Inside f y (2*w) → ‖S f-T f‖ ≤ A*F*‖f‖

def replayTail (κ R w : ℝ) := Real.exp (-(κ/2*(R/w)))

theorem replayTail_pos : 0 < replayTail κ R w := Real.exp_pos _

theorem replay_piece (hx : 256 ≤ X) (hw : w ≤ 1) (hw₀ : 0 < w)
    (hS : ‖S‖ ≤ X^8) (hV : ‖V‖ ≤ X^8) (hW : ‖W‖ ≤ X^8)
    (hh : LocalMatch V W y (R/2)) (ht : Rapid T w C J)
    (hc : 0 ≤ C) (hc' : C ≤ X^8) (hj : κ/2 ≤ J) (hr : 0 ≤ R)
    (f : E₀) (hf : Inside f y (2*w)) :
    ‖S ((W-V) (T f))‖ ≤ X^25/3*replayTail κ R w*‖f‖ := by
  refine (rapid_difference hw hw₀ hS hV hW hh ht hc f hf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (by have := lt_of_lt_of_le (by norm_num : (0:ℝ) < 256) hx; positivity)) (norm_nonneg _))
  · have hp : 0 < X := lt_of_lt_of_le (by norm_num) hx
    refine (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2*(X^8)^2)).trans ?_
    have hb : 6 ≤ X := le_trans (by norm_num) hx
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ X^24 by positivity)]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hj
    (div_nonneg hr hw₀.le)))

theorem replay_regular (hx : 256 ≤ X) (hw : w ≤ 1) (hw₀ : 0 < w)
    (hs : Secure d t a M) (hm : M ≤ X^8)
    (hV : ‖d.V z‖ ≤ X^8) (hW : ‖d.V z'‖ ≤ X^8)
    (hh : LocalMatch (d.V z) (d.V z') y (R/2)) (ht : Rapid (reaction d t a z) w C κ)
    (hc : 0 ≤ C) (hc' : C ≤ X^8) (hk : 0 < κ) (hr : 0 ≤ R) :
    ReplayLocal (reaction d t a z) (reaction d t a z') y w (X^25) (replayTail κ R w) := by
  have hp : 0 < X := lt_of_lt_of_le (by norm_num) hx
  have hu : X^8 ≤ X^25 := pow_le_pow_right₀ (le_trans (by norm_num) hx) (by decide)
  refine ⟨(hs.solve z).2.trans (hm.trans hu),(hs.solve z').2.trans (hm.trans hu),
    hs.symmetric z,hs.symmetric z',?_⟩
  intro f hf
  rw [← ContinuousLinearMap.sub_apply,replay_law hs,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  refine (replay_piece hx hw hw₀ ((hs.solve z').2.trans hm) hV hW hh ht
    hc hc' (half_le_self hk.le) hr f hf).trans ?_
  have he : 0 < replayTail κ R w := replayTail_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) (by norm_num)) he.le) (norm_nonneg _)

namespace ReplayPair
variable (p : ReplayPair d e G G' a L w t δ B X u)
include p

theorem fund : X ≤ X^8 := (show X ≤ 2*X by linarith only [p.pos]).trans p.ample

theorem slope_bound (z : Ω) : ‖replaySlope d e u z‖ ≤ X := by
  refine (norm_smul_le ((u⁻¹:ℝ):ℂ) (e.V z-d.V z)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact p.change z

end ReplayPair
end Critical.LinearFlow.Meter

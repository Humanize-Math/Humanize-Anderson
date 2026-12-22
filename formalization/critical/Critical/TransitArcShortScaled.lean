import Critical.TransitArcShortUnit

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShortScaledInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcShortScaledSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

def responsePrice (δ J : ℝ) :=
  (1/δ)*(16*(1+J/δ)+J/δ+256*(1/δ))

structure ScaledMotion (d e : Modes.Sample Ω) (t u J : ℝ) : Prop where
  positive : 0 ≤ J
  base : ∀ z, ‖d.V z‖ ≤ J/t
  slope : ∀ z, |u⁻¹| * ‖e.V z-d.V z‖ ≤ J/t

theorem ScaledMotion.impulse (h : ScaledMotion d e t u J) (z : Ω) :
    ‖replaySlope d e u z‖ ≤ J/t := by
  refine (norm_smul_le ((u⁻¹:ℝ):ℂ) (e.V z-d.V z)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h.slope z

namespace ReplayPair
variable (b : ReplayPair d e G G' a L w t δ B X u)
include b

theorem scaled_response (k : ScaledMotion d e t u J) (z : Ω) :
    ‖replayQuotient d e a L t u z‖ ≤ t*responsePrice δ J := by
  have ht := b.safe.positive
  have hd := b.lower
  have hj := k.positive
  have he : t/δ ≤ t*(1/δ) := by rw [← mul_div_assoc,mul_one]
  have hs := replay_source_estimate b.safe le_rfl (inv_ne_zero b.step.ne')
    (div_nonneg hj ht.le) (div_nonneg hj ht.le) b.cube b.cube' b.kinetic b.kinetic'
    b.speed k.base k.slope z
  have hv : replaySourcePrice (J/t) (J/t) (t/δ) = replaySourcePrice J J (1/δ) := by
    unfold replaySourcePrice
    field_simp
  rw [hv] at hs
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold responsePrice; positivity) ?_
  intro f
  have hf := replayDrive_bound b.safe he b.small b.direction b.step
    ((b.small_step b.short).trans (by norm_num)) z hs f
  rw [replayQuotient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    replayDrive_eq b.safe b.safe']
  refine ((reaction e t (a+u • L) z).le_of_opNorm_le (b.safe'.solve z).2 _).trans
    ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_)
  unfold responsePrice replayCost replaySourcePrice
  ring

end ReplayPair
end Critical.LinearFlow.Meter

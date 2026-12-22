import Critical.TransitArcReplayForce
import Critical.TransitArcReplayChord

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayDriveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayDriveSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

def replayCost (J B D : ℝ) := replaySourcePrice J B D + 256*D

variable {X : E₀ → E₀}

theorem replayDrive_bound (hd : Secure d t a M) (hD : M ≤ t*D)
    (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/32) (z : Ω)
    (hx : ∀ f, ‖X f‖ ≤ replaySourcePrice J B D*‖f‖) (f : E₀) :
    ‖replayDrive hd X L h z f‖ ≤ replayCost J B D*‖f‖ := by
  have ht := hd.positive
  have hh' := screenStep_bound ht ha hl hh hu
  rw [replayDrive,replayCost,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hx f) ?_)
  exact ((screenStep t a L h).le_of_opNorm_le hh' _).trans
    ((mul_le_mul_of_nonneg_left ((reaction d t a z).le_of_opNorm_le
      ((hd.solve z).2.trans hD) f) (by positivity)).trans_eq (by field_simp; ring))

theorem replayDrive_diff (hd : Secure d t a M) (hD : M ≤ t*D)
    (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hu : 0 < u) (hh : u ≤ h) (ht' : h ≤ 1/32) (z : Ω) (f : E₀) :
    ‖replayDrive hd X L u z f - replayDrive hd X L h z f‖ ≤ 8192*D*h*‖f‖ := by
  have ht := hd.positive
  have hp := hu.trans_le hh
  have hb : ‖screenStep t a L h - screenStep t a L u‖ ≤ 8192/t*h := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (screenJet t a L) _).trans ?_
    rw [norm_sub_rev (screenJet t a L)]
    exact (add_le_add (screenStep_error ht ha hl hp ht')
      ((screenStep_error ht ha hl hu (hh.trans ht')).trans
        (mul_le_mul_of_nonneg_left hh (by positivity)))).trans_eq (by ring)
  rw [replayDrive,replayDrive,sub_sub_sub_cancel_left,← ContinuousLinearMap.sub_apply]
  exact ((screenStep t a L h - screenStep t a L u).le_of_opNorm_le hb _).trans
    ((mul_le_mul_of_nonneg_left ((reaction d t a z).le_of_opNorm_le
      ((hd.solve z).2.trans hD) f) (by positivity)).trans_eq (by field_simp; ring))

theorem Secure.relax (hd : Secure d t a M) (hD : M ≤ D) : Secure d t a D := by
  refine ⟨hd.positive,hd.small,hd.amount.trans_le hD,?_⟩
  intro z f
  have hg := hd.gap z f
  exact hg.trans (mul_le_mul_of_nonneg_right hD (nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans hg) hd.amount))

end Critical.LinearFlow.Meter

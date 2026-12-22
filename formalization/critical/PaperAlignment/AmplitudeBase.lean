import PaperAlignment.AmplitudeTape
import PaperAlignment.AmplitudeCorrection
import PaperAlignment.OrbitDomain

/-! Initial clipping and the full mask of each insertion commute
with the same pullback. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
open Tangent.FreeSum TopologicalSpace
open scoped ContinuousMap
open Shield Shield.Alarm Seed
variable {β : ℝ} {s : Setup β} {m : Method s} (r : Axes)
open Screen Shield.Method
open Shield.Method.Vary.Gauge.Room (rotateTape)
variable {N τ n : ℝ} {j : ℕ}
theorem base_rotation (i : Cutoff) (B c : ℝ) (d : Kinetic) (z : Method.Tape j)
    (f : UnitTorusL2) :
    (base i B c d j).V (rotateTape r z) (r.pull f) =
    r.pull ((base i B c d j).V z f) := by
  let F (u : Method.Tape j) := initialEffectivePotential B i.strength i.ε (c-1) (u 0)
  change (-F (rotateTape r z)) (r.pull f) = r.pull ((-F z) f)
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,map_neg]
  congr 1
  unfold F initialEffectivePotential
  apply pull_multiplication
  intro x
  rfl

theorem multiplication_action {f g : C(UnitTorus,ℝ)} (h : ∀ x, g x = f (r.act x))
    (v : UnitTorusL2) :
    Screen.multiplication g (r.pull v) = r.pull (Screen.multiplication f v) := by
  unfold Screen.multiplication
  exact pull_multiplication r (fun x => congrArg Complex.ofReal (h x)) v

theorem jitter_rotation (b : Mesh s N τ) (k : ℕ) (u : Method.Tape j) (x : UnitTorus) :
    jitter b j n k (rotateTape r u) x = jitter b j n k u (r.act x) := rfl

end Critical.Amplitude

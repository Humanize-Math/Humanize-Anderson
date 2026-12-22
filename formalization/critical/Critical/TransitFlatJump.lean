import Critical.TransitFlatFace
import Critical.TransitLevelFree
import Critical.StripRightSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatJumpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)
variable {U : ℝ}

theorem LevelPoint.last (h : g.LevelPoint w y f t) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => g.lastHeight (levelState j w y f s))
      (2*couplingAt (j+1) w y t * deriv (couplingAt (j+1) w y) t *
        terminalValue (g.sample (levelState j w y f t)) P) t := by
  have he := (h.line.smooth.pow 2).mul h.fixed
  refine HasDerivAt.congr_of_eventuallyEq (he.congr_deriv ?_) ?_
  · change ((2:ℕ):ℝ)*couplingAt (j+1) w y t ^ (2-1 : ℕ) * _ * _ + _ * 0 = _
    rw [mul_zero,add_zero,show (2-1:ℕ) = 1 by decide,pow_one,Nat.cast_ofNat]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact g.last_eq (h.line.domain s (Ioo_subset_Icc_self hs))

local notation "endTime" => -(β/2) * scale (j+1)

theorem LevelPoint.first (h : g.LevelPoint w y f t) (ht : t ∈ Ioo (0:ℝ) 1)
    (hf : g.FreeLevel (levelState j w y f t))
    (p : g.Shot (endTime))
    (he : |2*couplingAt (j+1) w y t * deriv (couplingAt (j+1) w y) t *
        terminalValue (g.sample (levelState j w y f t)) P| ≤ U)
    (hj : RightSlope (fun s => g.lastJump (levelState j w y f s)) t M) :
    RightSlope (fun s => p.scalarAt (levelInput j w y f s)) t (U+M) := by
  refine (RightSlope.of_derivative (h.last ht) he).minus hj ?_
  filter_upwards [h.velocity.continuousAt.eventually hf.around] with s hs
  change p.scalarAt (-scale (j+1),levelState j w y f s,0) = _
  rw [g.scalar_first p hs,lastJump,sub_sub_cancel]

end Gauge
end Critical.Shield.Method.Vary

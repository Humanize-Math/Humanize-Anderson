import Critical.TransitFlatTarget
import PaperAlignment.SecantControl

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantLastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Trajectory (RightSlope)
variable {f : ℝ → State} {e : State} {Q U : ℝ}

def secantInput (L : ℝ) (f : ℝ → State) (u : ℝ) : Input := (-L,f u,0)

theorem secantInput_deriv (L : ℝ) (hf : HasDerivAt f e r) :
    HasDerivAt (secantInput L f) (0,e,0) r :=
  (hasDerivAt_const _ _).prodMk (hf.prodMk (hasDerivAt_const _ _))

theorem ZeroMassTrack.last_zero (h : v.ZeroMassTrack J R T p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => v.lastHeight (secantPath p z c k i u)) 0 r := by
  refine (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu
  obtain ⟨_,hs,hh⟩ := h.2 _ (segment_mem hi hu)
  rw [secantPath,atChord,v.last_eq hs.toInside,← hh.actual,mul_zero]

theorem ZeroMassTrack.initial_side (h : v.ZeroMassTrack J R T p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hf : HasDerivAt (secantPath p z c k i) e r)
    (fr : v.FreeLevel (secantPath p z c k i r))
    (p₀ : v.Shot (-β*L)) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hj : ∀ i' : ℕ, v.terminalCut ≤ i' → i' < v.grid.k → v.grid.logPoint (i'+1) = -β*L →
      RightSlope (fun u => v.jumpAt i' (secantPath p z c k i u)) r (H/2)) :
    RightSlope (fun u => p₀.scalarAt (secantInput L (secantPath p z c k i) u)) r (U+H) := by
  have hd := secantInput_deriv L hf
  have hl := h.last_zero hi hr
  have h₀ : |(0:ℝ)| ≤ U := by rwa [abs_zero]
  refine (RightSlope.of_derivative hl h₀).minus (v.jump_slope hH hj) ?_
  filter_upwards [hd.continuousAt.eventually fr.around] with u hu
  change p₀.scalarAt (-L,secantPath p z c k i u,0) = _
  rw [v.scalar_first p₀ hu,lastJump,sub_sub_cancel]


end Gauge
end Critical.Shield.Method.Vary

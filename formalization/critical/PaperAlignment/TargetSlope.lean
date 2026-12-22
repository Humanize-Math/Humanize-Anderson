import PaperAlignment.TargetLine

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {ρ₀ : ℝ}

theorem TargetTrack.last_velocity (h : v.TargetTrack J R T ρ₀ p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt (secantPath p z c k i) e r) :
    HasDerivAt (fun u => v.lastHeight (secantPath p z c k i u))
      (2*(secantPath p z c k i r).2.1*e.2.1*ρ₀) r := by
  let f := secantPath p z c k i
  have hd : HasDerivAt (fun u => (f u).2.1) e.2.1 r :=
    (ContinuousLinearMap.fst ℝ ℝ Coordinates.Kinetic).hasFDerivAt.comp_hasDerivAt r
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Coordinates.Kinetic)).hasFDerivAt.comp_hasDerivAt r hf)
  have he : 2*(f r).2.1*e.2.1*ρ₀ = (e.2.1*(f r).2.1+(f r).2.1*e.2.1)*ρ₀ := by ring
  rw [show 2*(secantPath p z c k i r).2.1*e.2.1*ρ₀ = _ from he]
  refine ((hd.mul hd).mul_const ρ₀).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu
  obtain ⟨_,hs,hh⟩ := h.2 _ (segment_mem hi hu)
  change v.lastHeight (f u) = (f u).2.1*(f u).2.1*ρ₀
  dsimp only [f,secantPath,atChord]
  rw [v.last_eq hs.toInside,← hh.actual,sq]

theorem TargetTrack.initial_side (h : v.TargetTrack J R T ρ₀ p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hf : HasDerivAt (secantPath p z c k i) e r)
    (fr : v.FreeLevel (secantPath p z c k i r))
    (p₀ : v.Shot (-β*L)) (hU : |2*(secantPath p z c k i r).2.1*e.2.1*ρ₀| ≤ U) (hH : 0 ≤ H)
    (hj : ∀ i' : ℕ, v.terminalCut ≤ i' → i' < v.grid.k → v.grid.logPoint (i'+1) = -β*L →
      RightSlope (fun u => v.jumpAt i' (secantPath p z c k i u)) r (H/2)) :
    RightSlope (fun u => p₀.scalarAt (secantInput L (secantPath p z c k i) u)) r (U+H) := by
  have hd := secantInput_deriv L hf
  have hl := h.last_velocity hi hr hf
  refine (RightSlope.of_derivative hl hU).minus (v.jump_slope hH hj) ?_
  filter_upwards [hd.continuousAt.eventually fr.around] with u hu
  change p₀.scalarAt (-L,secantPath p z c k i u,0) = _
  rw [v.scalar_first p₀ hu,lastJump,sub_sub_cancel]


end Gauge
end Critical.Shield.Method.Vary

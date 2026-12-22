import PaperAlignment.SecantValid

import Critical.TransitArcStoppedInsertion
import Critical.FastGrowthStep

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFinalSwitchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Meter.Trace.Growth

theorem ZeroMassTrack.last_transport (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      let S := v.stripTable y p z c k i r
      let j := v.grid.firstFace y
      let a := chordAnchor p z k i
      S.d (j+1) = S.d j ∧
      S.P (j+1) =ᵐ[μ₀] Meter.changeScreen (S.d j) (S.t j) (S.t (j+1)) a (S.P j) := by
  let j := v.grid.firstFace y
  let a := chordAnchor p z k i
  have ha := (chord_node (Chord.safe_ends hx hz v.pos) hi).trans (w.region.range.small.trans hs)
  have he : v.stoppedSample y p z c k i (j+1) = v.stoppedSample y p z c k i j := by
    simp [stoppedSample,stopIndex,j]
  obtain ⟨_,_,_,h₀⟩ := h.stopped_regular w hx hz hs hi ho ha j
  obtain ⟨_,_,_,h₁⟩ := h.stopped_regular w hx hz hs hi ho ha (j+1)
  rw [he] at h₁
  filter_upwards [h₀.pulse_transport (μ:=μ₀) h₁] with r hr hu
  refine ⟨congrFun he r,?_⟩
  change Meter.pulse (v.stoppedSample y p z c k i (j+1)) (v.stopTime y (j+1)) a r =ᵐ[μ₀] _
  rw [he]
  exact hr hu

theorem zero_change_cost (E : ℝ) (hε : 0 < ε)
    (S : Meter.Table (Space Ω)) (j : ℕ) (a U : Coordinates.Kinetic) (σ : ℝ)
    (he : S.d (j+1) = S.d j)
    (hp : S.P (j+1) =ᵐ[μ₀] Meter.changeScreen (S.d j) (S.t j) (S.t (j+1)) a (S.P j)) :
    ∃ F G : ℝ, Meter.Insertion μ₀ (S.d j) (S.d (j+1)) (S.t (j+1)) a U
      (Meter.changeScreen (S.d j) (S.t j) (S.t (j+1)) a (S.P j)) (S.P (j+1)) σ F G ∧
      debit E F G ≤ E + ε := by
  let F₁ := variance (Meter.ordinary (S.d j) (S.t (j+1)) a 0) μ₀
  let F₂ := variance (Meter.observed (S.d j) (S.t (j+1)) a U
    (Meter.changeScreen (S.d j) (S.t j) (S.t (j+1)) a (S.P j)) σ) μ₀
  let F := 1 + Real.sqrt (max F₁ F₂)
  have hf : 0 < F := by unfold F; positivity
  have hv : max F₁ F₂ ≤ F^2 := by
    by_cases h : 0 ≤ max F₁ F₂
    · refine (Real.sq_sqrt h).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2)
      exact le_add_of_nonneg_left zero_le_one
    exact (le_of_not_ge h).trans (sq_nonneg _)
  have hc : Continuous (fun G => debit E F G) := by unfold debit; fun_prop
  have ht : ∀ᶠ G in 𝓝[>] (0:ℝ), debit E F G ≤ E + ε :=
    (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
      (ge_mem_nhds (by simpa [debit] using hε : debit E F 0 < E + ε))
  have hpos : ∀ᶠ G in 𝓝[>] (0:ℝ), 0 < G := self_mem_nhdsWithin
  obtain ⟨G,hg,hc'⟩ := (hpos.and ht).exists
  refine ⟨F,G,?_,hc'⟩
  rw [he]
  exact Meter.Insertion.same hp hf hg ((le_max_left _ _).trans hv) ((le_max_right _ _).trans hv)

end Gauge
end Critical.Shield.Method.Vary

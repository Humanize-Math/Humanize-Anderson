import PaperAlignment.SecantFamily

import Critical.TransitArcPrefixPaid

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantSparseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {hb : β ≤ 1/100000000}

theorem SecantWindow.sparse (v₀ : v.SecantWindow N J R T A K C H hb)
    (h : v.ZeroMassTrack J R T p z c) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    {j : ℕ} (hj : j < v.grid.k) :
    ∀ᶠ u in 𝓝 r, ∀ l, (law₀).real (v.labels (secantPath p z c k i u) j l) ≤
      Real.exp (-β*L) := by
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu l
  obtain ⟨_,hs,hin⟩ := h.2 _ (segment_mem hi hu)
  have ha : AlarmWindow β B L := ⟨v₀.scale.trans v₀.low,v₀.walk.time⟩
  exact v.labels_sparse ha hin hs (v₀.free hs hin).around.self_of_nhds hj l

end Gauge
end Critical.Shield.Method.Vary

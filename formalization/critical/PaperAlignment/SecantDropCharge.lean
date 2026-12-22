import PaperAlignment.SecantSparse
import PaperAlignment.SecantLive

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantDropChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {hb : β ≤ 1/100000000} {j : ℕ} {σ Z κ W₀ : ℝ} {a U : Coordinates.Kinetic}
    {d : GridDrop.Rates β D₀ Z κ} {P₁ P₂ : Space Ω → UnitTorusOperator}

local notation "line₀" => secantPath p z c k i
local notation "b₀" => (v.chartStage j ∘ line₀)
local notation "b₁" => (v.chartStage (j+1) ∘ line₀)
local notation "s₀" => v.grid.t j
local notation "s₁" => v.grid.t (j+1)
local notation "large₀" => GridDrop.envelope β L
local notation "jump₀" => GridDrop.jump β L

theorem SecantWindow.localized (v₀ : v.SecantWindow N J R T A K C H hb)
    (h : v.ZeroMassTrack J R T p z c) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hj : j < v.grid.k)
    (hc : (v.dropBudget d j hj).cost ≤ (jump₀)^2)
    (hw : Meter.Drop.LocalData (v.dropBudget d j hj) (v.grid.tiles j) μ₀
      (b₀) (b₁) r (s₀) (s₁) a U P₁ P₂ σ (large₀)) :
    Meter.Drop.Localized μ₀ (b₀) (b₁) r (s₀) (s₁) a U P₁ P₂ σ (large₀) (jump₀) := by
  have ha : ∀ᶠ u in 𝓝 r, ∀ l, (μ₀).real (v.chartLabels ((line₀) u) j l) ≤
      Real.exp (-β*L) := by
    filter_upwards [v₀.sparse h hi hr hj] with u hu l
    exact (v.labels_prob ((line₀) u) j l).symm.trans_le (hu l)
  have hc' := hw.charges (w:=d) (hn:=v.pos) (hr:=Real.sqrt_pos.mpr (v.grid.pos _))
    (ht:=Real.sqrt_le_one.mpr (v.grid.unit _ hj)) hc ha
  refine hc'.some.localized (fun _ => v.chartLabels_measurable _ _) ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu
  intro l y hy
  obtain ⟨_,hs,hin⟩ := h.2 _ (segment_mem hi hu)
  have hh : v.Room (-L,(line₀) u,0) := (v₀.free hs hin).around.self_of_nhds
  exact hh.chart_clear j y l hy

end Gauge
end Critical.Shield.Method.Vary

import PaperAlignment.SecantStages

import Critical.FastDropLive

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantLiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open private update_eq from Critical.FastDropLive
variable (s : Gauge W φ m B N)

def chartLabels (x : State) (n : ℕ) (l : Fin (s.grid.tiles n).n) : Set (Space Ω) :=
  let b := s.basePoint x
  m.active W φ b.i s.grid B b.c b.kinetic (Readout.reference b)
    s.rolling_good.2.1.1 n l

theorem chartLabels_measurable (x : State) (n : ℕ) (l : Fin (s.grid.tiles n).n) :
    MeasurableSet (s.chartLabels x n l) := CellsData.event_measurable _ _

variable {s} in
theorem Room.chart_delta (h : s.Room (-N,x,0)) (n : ℕ) (z : Space Ω) :
    (s.chartStage (n+1) x).V z - (s.chartStage n x).V z =
      (m.staged h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 n n).U (fun _ => true) (h.deck n z) := by
  let l := m.live W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 n
  let u := z
  have hh := m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n u n le_rfl
  rw [← update_eq]
  unfold Room.deck
  rw [hh,hh,update_eq,h.chartStage_eq,h.chartStage_eq]
  change l.start.V u + l.U (fun _ => true) u - l.start.V u = _
  rw [add_sub_cancel_left]

variable {s} in
theorem Room.chart_clear (h : s.Room (-N,x,0)) (n : ℕ) (z : Space Ω)
    (i : Fin (s.grid.tiles n).n)
    (hh : ∀ l ∈ Alarm.Mass.neighborhood (s.grid.tiles n) i 4, z ∉ s.chartLabels x n l)
    (f : UnitTorusL2)
    (hf : Alarm.Inside f ((s.grid.tiles n).center i) (Real.sqrt (s.grid.t (n+1)))) :
    ((s.chartStage (n+1) x).V z - (s.chartStage n x).V z) f = 0 := by
  rw [h.chart_delta]
  refine (insertion_cell h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 n i _ f hf).2 ?_
  intro l hl
  have h₀ : z ∉ m.active W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 n l := hh l hl
  rw [m.active_eq] at h₀
  exact h₀

end Gauge
end Critical.Shield.Method.Vary

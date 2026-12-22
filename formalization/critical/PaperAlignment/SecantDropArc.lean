import PaperAlignment.SecantSparse

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantDropArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {hb : β ≤ 1/100000000} {j : ℕ}

theorem SecantWindow.drop_arc (v₀ : v.SecantWindow N J R T A K C H hb)
    (h : v.ZeroMassTrack J R T p z c)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hj : j < v.grid.k) :
    let f := secantPath p z c k i
    let a := chordAnchor p z k i
    ∃ J M H : ℝ, Meter.Drop.Arc (v.chartStage j ∘ f) (v.chartStage (j+1) ∘ f)
      r (v.grid.t j) (v.grid.t (j+1)) a J M H := by
  intro f a
  have ha := (chord_node (Chord.safe_ends hx hz v.pos) hi).trans
    (v₀.strip.region.range.small.trans v₀.opening.small)
  have he (n : ℕ) : v.grid.t n ≤ (1+10*q.setup.δ/2)*v.grid.t n :=
    le_mul_of_one_le_left (v.grid.pos _).le (by linarith only [q.setup.pos])
  obtain ⟨J₀,_,C₀,h₀⟩ := h.strip_regular v₀.strip hx hz v₀.opening.small hi hj.le le_rfl (he _) ha
  obtain ⟨J₁,_,C₁,h₁⟩ := h.strip_regular v₀.strip hx hz v₀.opening.small hi hj.le
    (v.grid.step j hj).1 (v.grid.drift j hj).2 ha
  obtain ⟨J₂,_,C₂,h₂⟩ := h.strip_regular v₀.strip hx hz v₀.opening.small hi
    (Nat.succ_le_of_lt hj) le_rfl (he _) ha
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  refine ⟨J₀,J₁,J₂,hu.mono (fun u hu => (h₀.safe u hu).origin),
    hu.mono (fun u hu => (h₁.safe u hu).origin),
    hu.mono (fun u hu => (h₂.safe u hu).origin),?_,?_⟩
  · filter_upwards [hu] with u hu'
    obtain ⟨_,hs,hin⟩ := h.2 _ (segment_mem hi hu')
    have g : v.Room (-L,f u,0) := (v₀.free hs hin).around.self_of_nhds
    rw [Function.comp_apply,Function.comp_apply,g.chartStage_eq,g.chartStage_eq]
    exact (g.kinetic_stage _).trans (g.kinetic_stage _).symm
  intro y
  have hl : LipschitzOnWith ⟨C₀,h₀.rate⟩
      (fun u => (v.chartStage j (f u)).V y) (Icc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y' hy' => ?_
    rw [dist_eq_norm]
    exact (h₀.compare _ hx _ hy').1 y
  have hl' : LipschitzOnWith ⟨C₂,h₂.rate⟩
      (fun u => (v.chartStage (j+1) (f u)).V y) (Icc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y' hy' => ?_
    rw [dist_eq_norm]
    exact (h₂.compare _ hx _ hy').1 y
  exact (hl'.continuousOn.continuousAt hu).sub (hl.continuousOn.continuousAt hu)

end Gauge
end Critical.Shield.Method.Vary

import PaperAlignment.SecantDropInsert
import PaperAlignment.SecantPrefixCost

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantDropTotalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {K₀ : ℝ}
variable {hb : β ≤ 1/100000000} {j : ℕ} {σ Z κ W₀ : ℝ} {a U : Coordinates.Kinetic}
    {d : GridDrop.Rates β D₀ Z κ} {P₁ P₂ : Space Ω → UnitTorusOperator}

local notation "line₀" => secantPath p z c k i
local notation "b₀" => (v.chartStage j ∘ line₀)
local notation "b₁" => (v.chartStage (j+1) ∘ line₀)
local notation "s₀" => v.grid.t j
local notation "s₁" => v.grid.t (j+1)
local notation "large₀" => GridDrop.envelope β L
local notation "jump₀" => GridDrop.jump β L

open Meter.Trace.Growth

structure SecantLocalData (v : Gauge W φ m B L) (y : ℝ) (p z : State) (c : ℝ → ℝ)
    (k i : ℕ) (r : ℝ) (U : Coordinates.Kinetic) (σ : ℝ) (d : GridDrop.Rates β D₀ Z κ) : Prop where
  localTest : let S := v.stripTable y p z c k i r
              let f := secantPath p z c k i
              ∀ j < v.grid.firstFace y, ∀ hj : j < v.grid.k,
                Meter.Drop.LocalData (v.dropBudget d j hj) (v.grid.tiles j) μ₀
                  (v.chartStage j ∘ f) (v.chartStage (j+1) ∘ f) r (v.grid.t j) (v.grid.t (j+1))
                  (chordAnchor p z k i) U (S.P j) (S.P (j+1)) σ (GridDrop.envelope β L)

theorem SecantWindow.switches (v₀ : v.SecantWindow N J R T A K₀ C H hb)
    (h : v.ZeroMassTrack J R T p z c)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (ho : v.Observation y)
    (hd : DropWindow q B L d) (hw : v.SecantLocalData y p z c k i r U σ d)
    (hP : let S := v.stripTable y p z c k i r
          ∀ j ≤ S.n, ∀ᵐ x ∂μ₀, HasDerivAt
            (fun u => Meter.reaction ((v.stripTable y p z c k i u).d j) (S.t j) (chordAnchor p z k i) x)
            (S.P j x) r) :
    let S := v.stripTable y p z c k i r
    let a := chordAnchor p z k i
    ∀ j < S.n-1, Meter.Insertion μ₀ (S.d j) (S.d (j+1)) (S.t (j+1)) a U
      (Meter.changeScreen (S.d j) (S.t j) (S.t (j+1)) a (S.P j)) (S.P (j+1)) σ
      (GridDrop.envelope β L) (GridDrop.jump β L) := by
  intro S a j hj
  have hj' : j < v.grid.firstFace y := by simpa only [S,stripTable,Nat.add_sub_cancel] using hj
  have hn := hj'.trans_le ho.bound
  have hv := h.table_valid v₀.strip hx hz v₀.opening.small hi ho hr
  have hn₀ : j ≤ S.n := by omega
  have hn₁ : j+1 ≤ S.n := by omega
  obtain ⟨he,hf⟩ := v.secant_before_stop y p z c k i hj'.le
  obtain ⟨he',hf'⟩ := v.secant_before_stop y p z c k i (Nat.succ_le_of_lt hj')
  have hp := hP j hn₀
  have hq := hP (j+1) hn₁
  change Meter.Insertion μ₀ (v.stoppedSample y p z c k i j r)
    (v.stoppedSample y p z c k i (j+1) r) (v.stopTime y (j+1)) a U
    (Meter.changeScreen (v.stoppedSample y p z c k i j r) (v.stopTime y j) (v.stopTime y (j+1))
      a (S.P j)) (S.P (j+1)) σ (large₀) (jump₀)
  rw [he,he',hf,hf']
  refine v₀.drop_insert h hx hz hi hr hn (hd.cost _ _ _) (hw.localTest j hj' hn)
    (hv.marked j hn₀) (hv.marked (j+1) hn₁) ?_ ?_
  · rw [← hf,← he]
    exact hp
  rw [← hf',← he']
  exact hq

end Gauge
end Critical.Shield.Method.Vary

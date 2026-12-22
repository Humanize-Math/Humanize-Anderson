import PaperAlignment.FixedMatrix
import PaperAlignment.FixedResponses

/-! Continuity of the mixed bound when the two measurements coalesce. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

variable (v : Input)

include h in
theorem matrix_open (hw : ∀ᶠ u in 𝓝 w, g.Room u) :
    ∀ᶠ u in 𝓝 w, g.Room u ∧ Allows β w u.2.1 ∧ Allows β u w.2.1 ∧ Allows β u u.2.1 := by
  have hp := q.beta
  filter_upwards [hw,Metric.ball_mem_nhds w (show 0 < β/256 by positivity)] with u hu hd
  have hd' : dist u w ≤ β/256 := (Metric.mem_ball.mp hd).le
  have ht (i j) : |G u.2.1 i j - G w.2.1 i j| ≤ β/256 := by
    rw [← (values _ _ hu.inside).2.2,← (values _ _ h.inside).2.2]
    exact (hu.matrix_dist h i j).trans hd'
  exact ⟨hu,⟨(room_small hu).le,fun i j => by rw [abs_sub_comm];exact ht i j⟩,
    ⟨(room_small h).le,ht⟩,⟨(room_small hu).le,fun i j => by rw [sub_self,abs_zero];positivity⟩⟩

include h in
theorem cross_limit (k : Grid 4) :
    Tendsto (fun u : ℝ => crossCost t₀ (2*(t₀/β)) (kinetic (w+u • v).2.1)
      (kinetic w.2.1) k) (𝓝 0) (𝓝 0) := by
  let a := kinetic w.2.1
  let b := kinetic v.2.1
  have h₀ : ‖a+(0:ℝ) • b‖ ≤ 1/8 := by simpa [a] using (room_small h).le
  have hs := (screen_jet (Mass.pos y) (room_small h) b).continuousAt
  have hc := (Frozen.ref_deriv (Mass.pos y) a b 0 k h₀).continuousAt
  have ht : ContinuousAt (fun u : ℝ => crossCost t₀ (2*(t₀/β)) (a+u • b) a k) 0 :=
    (((hc.pow 2).sub continuousAt_const).abs).add
      (continuousAt_const.mul (continuousAt_const.mul ((continuousAt_const.sub hs).norm)))
  have he : crossCost t₀ (2*(t₀/β)) (a+(0:ℝ) • b) a k = 0 := by simp [crossCost]
  have hT := ht.tendsto
  rw [he] at hT
  exact hT

end Shot
end Gauge
end Critical.Shield.Method.Vary

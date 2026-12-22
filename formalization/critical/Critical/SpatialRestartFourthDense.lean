import Critical.TangentThermalEnergyDense
import Critical.SpatialRestartFourthPulse
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticJointDenseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



variable {Y : ℝ} (a : s.Account Y) {z : ℕ → Ω} {b : ℕ → Input}
  (g : ∀ i, s.Room (b i))


open Spatial
open scoped ENNReal


theorem power_fails {c : Contact (ℕ → Ω) β} {d : ℕ → Contact (ℕ → Ω) β} {D : ℝ} (hd : 0 ≤ D)
    (hz : ¬ HeatPower c z D C) (hs : ∀ i, (d i).S = c.S)
    (hg : Tendsto (fun i => (d i).G z) atTop (𝓝 (c.G z))) :
    ∀ᶠ i in atTop, ¬ HeatPower (d i) z D C := by
  unfold HeatPower at hz
  simp only [not_forall] at hz
  obtain ⟨f,hf,hp,hn⟩ := hz
  have hf' : Continuous (fun T : Op => T f) := by fun_prop
  have ht := (hf'.tendsto _).comp hg
  by_contra! hh
  obtain ⟨b,hb,he⟩ := exists_seq_forall_of_frequently hh
  apply hn
  refine Fourth.Cost.limit (mul_nonneg hd (sq_nonneg _))
    (f:=fun i => (d (b i)).G z f) ?_ (ht.comp hb)
  intro i
  have hi := he i f hf (by rwa [hs])
  rwa [hs] at hi

include a in
theorem heat_power_open (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    {C D : ℝ} (hD : 0 ≤ D)
    (hz : ¬ HeatPower (h.contact hj hy) z D C)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ¬ HeatPower ((g i).contact hj hy) z D C := by
  exact power_fails (c:=h.contact hj hy) (d:=fun i => (g i).contact hj hy)
    hD hz (fun i => ((g i).true_arc_time hj hy).trans (h.true_arc_time hj hy).symm)
    (h.moving_arc_green a g hj hy he)

include a in
theorem power_closed {C D T : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hf : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u, A ≤ -u.1 ∧ ∃ E : Set (ℕ → Ω),
      (ν₀).real E ≤ T ∧ ∀ z ∉ E,
      HeatPower (d.contact hj hy) z D C) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ T ∧ ∀ z ∉ E,
      HeatPower (h.contact hj hy) z D C := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose g _hA E he hh using hg
  let F := {z | ¬ HeatPower (h.contact hj hy) z D C}
  have hx : (ν₀).real F ≤ T := by
    refine uniform_failure ht ?_ he
    filter_upwards [h.sample_move (Y:=Y) g hb] with z hz h'
    filter_upwards [h.heat_power_open a g hj hy hd h' hz] with n hn
    exact Classical.byContradiction fun hed => hn (hh n z hed)
  refine ⟨toMeasurable (ν₀) F,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact hx
  intro z hz
  exact Classical.byContradiction fun hn => hz (subset_toMeasurable (ν₀) F hn)


end Room
end Gauge
end Critical.Shield.Method.Vary

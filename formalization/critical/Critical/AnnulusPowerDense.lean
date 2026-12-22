import Critical.AnnulusPowerStable
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerDenseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Quartic

def Gather16 (hk : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) (D C : ℝ) : Prop :=
  (∀ i, ∀ hi : i < j, h.Observed16 (hi.trans_le hk) z D) ∧
  PowerArc16 (h.contact hk hy) z D C

include a in
theorem gather_limit16 {D : ℝ} (hd : 0 ≤ D)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0))
    (hf : ∀ i, (g i).Gather16 hj hy z D C) :
    h.Gather16 hj hy z D C := by
  constructor
  · intro l hl x r
    let f := (m.probes (Real.sqrt (s.grid.t (l+1)))).p r x
    have hc : Continuous (fun T : Op => T f) := continuous_id.clm_apply continuous_const
    have ht := h.moving_selected a g (hl.trans_le hj) he
    exact Mass16.limit ((hc.tendsto _).comp ht) (by positivity)
      (fun i => (hf i).1 l hl x r)
  intro f hh
  have hc : Continuous (fun T : Op => T f) := continuous_id.clm_apply continuous_const
  refine Mass16.limit ((hc.tendsto _).comp (h.moving_arc_green a g hj hy he))
    (mul_nonneg hd (sq_nonneg _)) ?_
  intro i
  have h₁ := (hf i).2 f hh
  rw [(g i).true_arc_time hj hy,← h.true_arc_time hj hy] at h₁
  exact h₁

include a in
theorem gather_closed16 {C D T : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hf : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u, ∃ E : Set (ℕ → Ω),
      (ν₀).real E ≤ T ∧ ∀ z ∉ E, d.Gather16 hj hy z D C) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ T ∧ ∀ z ∉ E,
      h.Gather16 hj hy z D C := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose v E he hh using hg
  let F := {z | ¬ h.Gather16 hj hy z D C}
  have hx : (ν₀).real F ≤ T := by
    refine uniform_failure ht ?_ he
    filter_upwards [h.sample_move (Y:=Y) v hb] with z hz h'
    by_contra hn
    obtain ⟨p,hp',hu⟩ := exists_seq_forall_of_frequently (show ∃ᶠ i in atTop, z ∉ E i
      from not_eventually.mp hn)
    exact h' (h.gather_limit16 a (fun i => v (p i)) hd hj hy (hz.comp hp')
      (fun i => hh (p i) z (hu i)))
  refine ⟨toMeasurable (ν₀) F,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact hx
  intro z hz
  exact Classical.byContradiction fun hn => hz (subset_toMeasurable (ν₀) F hn)


end Room
end Gauge
end Critical.Shield.Method.Vary

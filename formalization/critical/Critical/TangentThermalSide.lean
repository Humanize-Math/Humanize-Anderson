import Critical.TangentThermalPaid
import Critical.TangentFlowPulseBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator
variable {d} {c γ : ℝ} {i l : ℕ}

/-- All estimates used to pay for a switch are uniform in the trial, the
two heat locations, and the layer. -/
structure MarkedSchedule (s : Gauge W φ m B A) (N c γ : ℝ) : Prop where
  ready : ReadySwitch s
  small : 1/β ≤ Real.exp A
  panel : ∀ {w} (h : s.Room w) {l} (hl : l < s.grid.k), h.MarkedPanel hl γ
  outside : ∀ {j : ℝ}, 0 ≤ j → j ≤ q.setup.loss.K*A →
      j*((2*(A^(0+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      j*((2*(A^(0+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      Real.exp (-(1/50)*A) ≤ Real.exp (-(1/100)*A)
  price : ∀ {g E t H : ℝ}, 1 ≤ g*A → 0 ≤ E → E ≤ Real.exp (-(1/100)*A) →
      0 < t → t ≤ 1 → 0 ≤ H → Cubic.Warm.reach N*H/t^3*E^(1/8:ℝ)+markedAllowance A c γ*H ≤
        (insertionRate N*g^2)*H/t^3/2

omit [StandardBorelSpace Ω] in
theorem marked_schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {θ A : ℝ} (s : Gauge W φ m B A), Fit N A θ → MarkedSchedule s N c γ := by
  obtain ⟨γ,hγ,hy⟩ := Room.marked_panel q
  refine ⟨γ,hγ,?_⟩
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (hy.and ((marked_exception q.setup.loss.K).and
      ((marked_price hγ c).and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)))))))
  filter_upwards [eventually_ge_atTop A₀,pulseRoom W φ m B] with N hn hp θ A s f
  obtain ⟨hr,hh,hq,hw,hβ⟩ := h₀' A (hn.trans f.low)
  exact ⟨hr s,hβ,fun {_} h {_} hl => hh h hl (hr s) ((hp f h).1 _ hl),hq,
    fun hg => hw f.positive.le f.low hg⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem erased (hb : MarkedSchedule s N c γ) (hs : d.SafeCost) (hj : j < endIndex)
    (hl : l < indices (j+1)) (ha : d.Pulses) (p : Ends) :
    ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(1/100)*A) ∧
      ∀ z ∉ E, z ∈ (h₀).safe (l+1) ∧ (h₀).Quiet (l+1) 0 p.1 z ∧ (h₀).Quiet (l+1) 0 p.2 z := by
  have hc : l+1 ≤ s.grid.k := (show l+1 ≤ indices (j+1) from hl).trans (s.scheduled d.fit d.small hj).bound
  have hh : (h₀).Activation (l+1) (Real.exp (-(1/50)*A)) :=
    fun i hi => ha hj i (hi.trans_le hl)
  obtain ⟨U,hu,h₁,h₂⟩ := (h₀).quiet_ball hc hh (Real.exp_pos _).le 0 p.1
  obtain ⟨V,hv,h₃,h₄⟩ := (h₀).quiet_ball hc hh (Real.exp_pos _).le 0 p.2
  have he := (measureReal_mono (μ:=(ν₀))
    (compl_subset_compl.mpr (Shot.later_safe (h₀) (show l+1 ≤ indices (j+1) from hl)))).trans
      (hs (j+1) hj)
  have he' : (ν₀).real ((h₀).safe (l+1))ᶜ ≤ Real.exp (-(1/50)*A) := by
    refine he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ s.pos.le))
    linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  refine ⟨U ∪ V ∪ ((h₀).safe (l+1))ᶜ,(hu.union hv).union ((h₀).safe_meas hc).compl,?_,?_⟩
  · have hk := (Nat.cast_le.mpr hc).trans s.grid.count
    exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₁ h₃)) he').trans
        (hb.outside (Nat.cast_nonneg _) hk))
  · intro z hz
    simp only [Set.mem_union,Set.mem_compl_iff,not_or,not_not] at hz
    exact ⟨hz.2,h₂ z hz.1.1,h₄ z hz.1.2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary


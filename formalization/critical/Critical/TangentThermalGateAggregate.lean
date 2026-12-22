import Critical.TangentThermalGateRange
import Critical.TangentThermalGateTail
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalGateAggregateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


variable {E : Set (ℕ → Ω)} {t γ : ℝ} {o : ℕ} {p : Ends}
theorem gatePrice_nonneg (q : Plan β) (ha : 0 ≤ A) {S : ℝ} (hs : 0 ≤ S) (o : ℕ) :
    0 ≤ gatePrice q A S o := by
  have hh : 0 ≤ heatPeak := by
    unfold heatPeak
    have := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
    positivity
  have hb := q.beta
  have hm := q.setup.nonneg
  unfold gatePrice
  positivity

theorem gateError_nonneg (A γ : ℝ) : 0 ≤ gateError A γ := by unfold gateError; positivity

variable {d}
theorem GateRates.contracted {hi : i ≤ endIndex}
    (h : d.GateRates X hi E l p.2 o L) (hx : Regime C N θ)
    (hs : d.Scalable X H c)
    (ha : 1 ≤ A) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hil : indices i ≤ l) (hu : radiusTime t ≤ A^o*(d.site hi).S) (hL : 0 ≤ L)
    (hE : E ⊆ (h₀).safe l) (hp : (h₀).Port hl ht γ)
    (he : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1) :
    Capped ((ν₀).restrict E) 16
      (Shot.changeJet ((h₀).contact hl ht) (d.force hi hi X) (d.supplied X hi l) p)
      (gatePrice q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) := by
  have hS := (s.grid.onArc hl ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hS
  rw [RealAxis.HeatSymbol.time,neg_neg] at hS
  obtain ⟨Y,hY,hY',h'⟩ := d.past_rates X hi h ha (Alarm.Mass.pos t) hS hl hu hL
  have h₁ := hs.supplied16 hi hl
  have h₂ := hs.supplied16 hi (s.scheduled d.fit d.small hi).bound
  rw [d.supplied_level] at h₂
  obtain ⟨U,hU,hU'⟩ := (h₁.sub h₂ (by decide)).mono_measure
    (Measure.restrict_le_self (s:=E))
  have hB := hY'.scale (gatePrice q A (radiusTime t) o)
  have hC := hU.scale (gateError A γ)
  rw [Real.norm_of_nonneg (gatePrice_nonneg _ s.pos.le (Alarm.Mass.pos t).le _)] at hB
  rw [Real.norm_of_nonneg (gateError_nonneg _ _),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  refine ⟨_,hB.add hC (by decide),?_⟩
  have hh : ∀ᵐ z ∂(ν₀).restrict E, z ∈ (h₀).safe l :=
    ae_mono (Measure.restrict_mono hE le_rfl) (ae_restrict_mem ((h₀).safe_meas hl))
  filter_upwards [hh,hU',ae_restrict_of_ae (d.past_sum hi X hx hl hil)] with z hz hz' hz''
  refine (d.gate_tail hl ht hp he _ _ z p (o:=o) (hY z) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (gateError_nonneg _ _)))
  intro u hu
  rw [hz'' hz]
  exact h' z u hu

end Board
end Gauge
end Critical.Shield.Method.Vary

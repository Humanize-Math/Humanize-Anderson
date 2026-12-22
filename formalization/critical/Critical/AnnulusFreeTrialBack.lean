import Critical.AnnulusFreeRareGather
import Critical.SpatialRestartRelayRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointTrialBackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1140000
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

open Shot.Backheat Room Shot

theorem Scalable.raise {c H' : ℝ} (h : d.Scalable X H c) (hu : H ≤ H') :
    d.Scalable X H' c := by
  have hp := mul_le_mul_of_nonneg_left hu (Real.exp_pos (c*A)).le
  exact ⟨h.1.trans hp,fun i hi => (h.2.1 i hi).mono hp,
    fun {_} hi l hl => (h.2.2 hi l hl).mono hp⟩

/-- Pay for the bounded number of earlier readings before applying the
pointwise pulse estimate. Their allowed cost is larger for early trials. -/
theorem prior_trial_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (M c : ℝ) (hθ : 0 < θ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → d.Certified →
      Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H : ℝ},
      d.Scalable X H c → ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      (∀ i, j-(pdepth θ 32+1) ≤ i → i ≤ j → d.PulseSlope i (frozenExponent q m.H K)) →
      (∀ i, j-(pdepth θ 32+1) ≤ i → i ≤ j → d.physicalReadings.D i X ≤ A^(pdepth θ 32+1)*H) →
      d.BackBudget X hj H (κ/12000) := by
  let o := pdepth θ 32+1
  have hκ' : 0 < κ/2 := by positivity
  filter_upwards [prior_budget W φ m B K hloc hh M c hθ hκ',
    earlier_pulse_exponent hθ hκ' o 0] with N hb hgain
  intro A C J w s d hd hs hw j hj hsafe hcert h hg X H hv hX he ht i hi hik p
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hA := d.fit.positive.le.trans d.fit.low
  have hm : H ≤ A^o*H := le_mul_of_one_le_left hH (one_le_pow₀ hA)
  have hb' := hb d hd hs hw hj hsafe hcert h hg (Scalable.raise d hv hm)
    (hX.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)) he ht
  have hp := s.pos
  have h₁ : A^o*H ≤ Real.exp (κ/2/12000*N^(θ/2))*H := by
    refine le_trans ?_ (hgain hA d.fit.high hH)
    apply le_add_of_nonneg_right
    positivity
  refine (hb' i hi hik p).mono ?_
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary

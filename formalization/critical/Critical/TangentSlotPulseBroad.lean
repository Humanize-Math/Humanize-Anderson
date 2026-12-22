import Critical.TangentSlotWarmBound
import Critical.TangentSlotSignals
import Critical.TangentSlotPulseRotate
import Critical.TangentSlotPulseLarge
import Critical.TangentSlotMajor
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseBroadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotPulseBroadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseBroadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


variable {γ t : ℝ} {D : ℕ}


theorem pulse_broad (hs : d.DecisionSignals) (h : d.FrozenHigh X 256 (σ₀) c)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hl : l < s.grid.k)
    (ha : 1 ≤ A) (hc : 0 ≤ c) (hw : (σ₀) ≤ Real.exp (13*A)*H)
    (a : Contact (ℕ → Ω) β) (p : PT) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg a z x A L γ) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (2*Real.exp ((c+16)*A)*H) ∧
      ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l),
        ‖pulseChange a 0 (d.changeResponse X hi hk l) p z‖ ≤ (L/a.S)^2 * Z z := by
  obtain ⟨U,hU,hu⟩ := d.paused_amplitude hi hl ha hc h
  obtain ⟨V,hV,hv⟩ := d.paused_amplitude hk hl ha hc h
  have hn : 0 < (σ₀) := Shot.factor_pos _ _ _ _
  refine ⟨_,((hV.norm.add hU.norm (by decide)).scale (σ₀)).mono ?_,?_⟩
  · rw [Real.norm_of_nonneg hn.le,show (c+16)*A = 13*A+(c+3)*A by ring,Real.exp_add]
    exact (mul_le_mul_of_nonneg_right hw (by positivity :
      0 ≤ Real.exp ((c+3)*A)+Real.exp ((c+3)*A))).trans_eq (by ring)
  filter_upwards [d.supplied_scale hi X hl.le,d.supplied_scale hk X hl.le,
    ae_restrict_of_ae hu,ae_restrict_of_ae hv] with z h₁ h₂ hu' hv'
  have hb : ‖d.changeResponse X hi hk l z‖ ≤ (σ₀)*(‖V z‖+‖U z‖) := by
    unfold changeResponse
    rw [←d.updated_direction,h₁,h₂,←hs.state hl.le hi,←hs.state hl.le hk,
      ←smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg hn.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((le_add_of_nonneg_left (by positivity)).trans hv')
        ((le_add_of_nonneg_left (by positivity)).trans hu'))) hn.le
  rw [pulseChange,Pi.zero_apply,sub_zero]
  have hS := a.positive
  refine (norm_inner_le_norm _ _).trans ?_
  have hq := (d.changeResponse X hi hk l z).le_opNorm (a.G z (normalPulse a p.2))
  refine (mul_le_mul (hp z p.1).1 (hq.trans (mul_le_mul hb (hp z p.2).1
    (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  change L/a.S*((σ₀)*(‖V z‖+‖U z‖)*(L/a.S)) = (L/a.S)^2 * ((σ₀)*(‖V z‖+‖U z‖))
  ring
end Board
end Gauge
end Critical.Shield.Method.Vary


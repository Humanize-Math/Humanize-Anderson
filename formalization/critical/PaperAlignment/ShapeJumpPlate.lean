import PaperAlignment.ShapeSolveDualPlate
import Critical.TangentSlotPulsePlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpPlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
local notation "history" => Room.records d.room.self_of_nhds (r₀)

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

variable {t γ : ℝ} {D : ℕ}

open Alarm.OffBall

local instance shapeJumpPlateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpPlateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Spatial

variable {η : ℝ}

theorem shapePulsePlates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hK : shapeProbeWidth W q B m.H K ≤ m.C)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {η : ℝ}, 0 < η → ∀ᶠ A in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {N M θ : ℝ} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (d : Board s w N θ M),
      -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → Through (s.rolling A w.2.1) P (-A/100) (2*R) →
        d.PulsePrices (frozenExponent q m.H K) η := by
  let ζ₀ := plateDepth (frozenExponent q m.H K)
  obtain ⟨he,hsoft⟩ := Room.segment_joint_inputs W φ ψ m hB family
    (ζ₀:=ζ₀) hc hT hh hδ hβ
  have hw := Room.shape_heat W φ ψ m hB family (ζ₀:=ζ₀) he hT hh hδ hβ
  have hv' := Room.shape_dual_plate W φ ψ m hB K hK hloc family he hsoft hT hh hδ hβ
  filter_upwards [hw,hv'] with R hw hv J η hη
  filter_upwards [hw J hη pulse_const_nonneg,
    hv J (by norm_num : (0:ℝ)<1/2) (by norm_num), eventually_ge_atTop (1/η^2)]
    with A hw hv hA tₛ htₛ N M θ s w d hw₀ hP hThrough l hℓ t ht ht'
  obtain ⟨E,hE,hm,hy⟩ := hw htₛ d.room.self_of_nhds hℓ ht hw₀ hP ht' hThrough
  obtain ⟨F,hF,hf,hp⟩ := hv htₛ d.room.self_of_nhds hw₀ hP hThrough hℓ (ht.1.trans ht')
  have hs : DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B :=
    sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B
  refine d.pulse_event (c:=frozenExponent q m.H K)
    (by linarith only [slot_exponent m K]) hℓ ht hs hE hF hm hf hy ?_
  have hS : Real.exp (A^(1/2:ℝ)) ≤ Real.exp (η*A) := by
    rw [Real.exp_le_exp,←Real.sqrt_eq_rpow]
    have h₁ := (div_le_iff₀ (pow_pos hη 2)).mp hA
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hη.le s.pos.le,
      by nlinarith only [mul_le_mul_of_nonneg_right h₁ s.pos.le]⟩
  filter_upwards [hp (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)] with z hz
  intro he' hs' u hu
  obtain ⟨ha,hb,hc'⟩ := hz he' hs' u hu
  exact ⟨ha,fun i hi => (hb i hi).trans (mul_le_mul_of_nonneg_right hS (s.grid.pos _).le),hc'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

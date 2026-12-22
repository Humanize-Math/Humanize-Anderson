import Critical.TangentThermalSlotPrices
import Critical.TangentThermalEnergyDense
import Critical.SpatialTotalPlate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSlotEventsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {t γ : ℝ} {D : ℕ}

open Alarm.OffBall

local instance thermalSlotEventSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance thermalSlotEventBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def depthFor (c : ℝ) : Spatial.Deep.Depth :=
  ⟨32*(|c|+16),by linarith only [abs_nonneg c]⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem clip_depth (hH : crudePrice m + 2 ≤ H) (h : Clipping W φ (128*H) B) :
    Clipping W φ (64*(depthFor (2*historyExponent m+60)).val) B := by
  obtain ⟨T,ht⟩ := h
  have he : 64*(depthFor (2*historyExponent m+60)).val ≤ 128*H := by
    have hh := historyExponent_nonneg m
    dsimp only [depthFor]
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*historyExponent m+60)]
    linarith only [hH,crudePrice_history m,hh]
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add he (le_refl 1))) i.length_pos.le))⟩

theorem clip_pair {c A : ℝ} (hA : 1 ≤ A) :
    Real.exp (-(8*(depthFor c).val)*A)+Real.exp (-(5*(depthFor c).val)*A) ≤
      Real.exp (-128*((|c|+16)*A)) := by
  let t := (depthFor c).val
  have ht : 1 ≤ t := (depthFor c).property
  have h₁ : 1 ≤ t*A := one_le_mul_of_one_le_of_one_le ht hA
  have h₂ : 2 ≤ Real.exp (t*A) := by linarith only [h₁,Real.add_one_le_exp (t*A)]
  have he : Real.exp (-(8*t)*A) ≤ Real.exp (-(5*t)*A) := by
    rw [Real.exp_le_exp]
    linarith only [h₁]
  refine (add_le_add he le_rfl).trans ?_
  rw [←two_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  dsimp only [t,depthFor]
  ring_nf

/-- Equality of the physical and frozen calibration rules. -/
def DecisionJets (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {k : ℕ}, k ≤ s.grid.k →
    h.AgreesAt k ∧ h.frozenSafe k = h.safe k ∧ ∀ n z,
      h.frozenNoise (coord n) k z = h.jointRate (coord n) k z

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem active_event (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hp : DecisionJets W φ m B)
    {E F : Set (ℕ → Ω)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (he : (ν₀).real E ≤ Real.exp (-(8*(depthFor c).val)*A))
    (hf : (ν₀).real F ≤ Real.exp (-(5*(depthFor c).val)*A))
    (ha : ∀ z ∉ E,
      HeatCharge ((h₀).contact hl ht) z s.startTime A (silentSize A) heatConst)
    (hb : ∀ᵐ z ∂ν₀, z ∉ F → z ∈ (h₀).frozenSafe l →
       (h₀).EnergyBound (π₀) l (silentSize A) z) :
    d.ActiveCharge c hl ht := by
  obtain ⟨_,hs,hn⟩ := hp (h₀) hl
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add he hf).trans (clip_pair (by linarith only [s.large]))),?_⟩
  filter_upwards [ae_restrict_mem ((h₀).safe_meas hl),ae_restrict_of_ae hb] with z hz hv hnot
  rw [←hs] at hz
  exact ⟨(h₀).frozenSafe_good hz,hn _ z,hv (fun h => hnot (.inr h)) hz,
    ha z (fun h => hnot (.inl h))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

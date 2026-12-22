import Critical.TransitArcGreenSelect
import Critical.TangentSlotRanged
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenRarePointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance arcGreenRarePointSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenRarePointBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ


variable {e r : ℕ}


local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)



private theorem point_split_price (hA : 4 ≤ A) :
    Real.exp (-17*A) + Real.exp (-17*A) ≤ Real.exp (-16*A)/2 := by
  have hh : 4 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  rw [show -16*A = -17*A+A by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (-17*A)).le]

theorem point_paid (g : Regime C N θ) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hkj : k ≤ j) (hlo : lo ≤ k) (p : PT) (hres : d.ThermalReserve 256)
    (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A)))
    (h : d.EarlyMajor hk hj X lo p ρ a₁ a₂ E) {F : Set (ℕ → Ω)} {b : ℝ} (hb : a₂ ≤ b) :
    d.OldMajor hk hj X lo p ρ a₁ b F := by
  obtain ⟨G,Q,hG,hQ,hh⟩ := h
  obtain ⟨hp⟩ := d.panel hres hk X
  have hq : Bound ν₀ 128 (E.indicator (hp.read p)) (Real.exp (-17*A)) := by
    refine (((hp.high p).short E he).indicator hm).mono ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [s.pos]
  let Z z := ‖Q z‖ + ‖E.indicator (hp.read p) z‖
  refine ⟨G,Z,hG.mono le_rfl hb le_rfl,(hQ.norm.add hq.norm (by decide)).mono
    (point_split_price (by linarith only [s.large])),?_⟩
  have hsafe : ∀ᵐ z ∂d.pointLaw j, z ∈ (h₀).safe (ind k) :=
    (ae_restrict_mem ((h₀).safe_meas (d.restart_level_open hj).le)).mono
      (fun _ hz => restart_safer (h₀) (d.level_le hj hkj g) hz)
  have hσ : 0 < (σ₀) := Shot.factor_pos _ _ _ _
  filter_upwards [hh,hsafe,ae_restrict_of_ae hp.actual] with z hz hs hh'
  intro _
  have hZ : 0 ≤ Z z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hZ]
  by_cases h : z ∈ E
  · refine ⟨k,hlo,hkj,?_⟩
    have hu : ‖Reading.report (d.site hk).positive (d.current hk hk X z) p‖/(σ₀) ≤ Z z := by
      unfold Z
      rw [indicator_of_mem h,hh' p,indicator_of_mem hs]
      exact (Real.le_norm_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp (hu.trans (le_add_of_nonneg_left (norm_nonneg _)))
  obtain ⟨i,hi,hi',hv⟩ := hz h
  exact ⟨i,hi,hi',hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _))) hσ.le)⟩

theorem point_remote (g : Regime C N θ) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hkj : k ≤ j) (hlo : lo ≤ k) (p : PT) (ha : 0 ≤ a₁) (hb : 0 ≤ a₂)
    (h : ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp (-17*A)) ∧
      ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) →
        ‖Reading.report (d.site hk).positive (d.current hk hk X z) p‖ ≤ (σ₀)*‖Z z‖) :
    d.OldMajor hk hj X lo p ρ a₁ a₂ E := by
  obtain ⟨Z,hZ,hz⟩ := h
  have ht := point_split_price (by linarith only [s.large] : 4 ≤ A)
  refine ⟨_,Z,(RawMajor.zero W ρ 128).mono ha hb (Real.exp_pos _).le,
    hZ.mono ((le_add_of_nonneg_left (Real.exp_pos _).le).trans ht),?_⟩
  have hsafe : ∀ᵐ z ∂d.pointLaw j, z ∈ (h₀).safe (ind k) :=
    (ae_restrict_mem ((h₀).safe_meas (d.restart_level_open hj).le)).mono
      (fun _ hz => restart_safer (h₀) (d.level_le hj hkj g) hz)
  filter_upwards [hsafe,ae_restrict_of_ae hz] with z hs hz
  intro _
  refine ⟨k,hlo,hkj,?_⟩
  rw [norm_zero,zero_add]
  exact hz hs

end Board
end Gauge
end Critical.Shield.Method.Vary

import Critical.SpatialRestartSelect
import Critical.TransitArcGreenShort
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenLooseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance greenLooseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance greenLooseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)
variable {G : ℝ} {r : ℕ} {χ : ℝ}

theorem loose_batch (hk : k ≤ endIndex) (X : TangentV) (i : ℕ)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A))) :
    Bound ν₀ 128 (d.hiddenBatch hk X i E) (Real.exp (-16*A)/2) := by
  have ha : Bound ν₀ 256 (d.batchSize hk X i) (Real.exp (23*A)) :=
    d.batch_total hk X i (by decide : (128:ℕ) ≠ 0) hn
  have hh := ((ha.limit (by decide : 128 ≤ 256)).norm.scale (small)).add
    (((ha.short E he).indicator hm).norm.scale (crude)) (by decide)
  refine hh.mono ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,
    show -42*A+23*A = -19*A by ring,
    show (historyExponent m+21)*A+(23*A+-((historyExponent m+61)*A)) = -17*A by ring,
    show -16*A = -17*A+A by ring,Real.exp_add]
  have hu : 4 ≤ Real.exp A := by
    have hh : 2 ≤ Real.exp (A/2) := by linarith only [s.large,Real.add_one_le_exp (A/2)]
    nth_rw 1 [show A = A/2 + A/2 by ring]
    rw [Real.exp_add]
    nlinarith only [hh]
  have hv : Real.exp (-19*A) ≤ Real.exp (-17*A) :=
    Real.exp_le_exp.mpr (by linarith only [s.pos])
  linarith only [hv,mul_le_mul_of_nonneg_left hu (Real.exp_pos (-17*A)).le]


theorem loose_local (hk : k < endIndex)
    (x : UnitTorus) (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A)))
    (b : d.ShortResponse hk.le X lo D x E G (small))
    (h : d.Selected hk.le X lo x (R₀) a₁ a₂) :
    d.LocalMotion hk.le X l lo D 16 a₁ a₂ G (d.normalizedRow hk X x) := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  let U z := ‖F (Pieces.project W z)‖ + ‖Q z‖ + d.hiddenBatch hk.le X lo E z
  refine ⟨U,_,?_,⟨d.hit_list hk.le X (le_refl lo) D x⟩,?_⟩
  · have hb := hQ.norm.add (d.loose_batch hk.le X lo hn hm he) (by decide)
    rw [add_halves] at hb
    unfold Bill
    simp only [one_mul]
    refine ⟨F,_,hF,hb,.of_forall fun z => ?_⟩
    unfold U
    rw [add_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_norm _).le le_rfl)
  filter_upwards [d.row_alternatives hk x hu hg b,hh] with z hz hz'
  obtain ⟨i,hi,hℓ,hq⟩ := hz'
  exact (hz i hi hℓ).trans (add_le_add ((add_le_add hq le_rfl).trans (Real.le_norm_self _)) le_rfl)


theorem green_selected (hk : k < endIndex) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude))
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A)))
    (b : d.ShortResponse hk.le X lo D x E (A^D) (small))
    (h : d.Selected hk.le X lo x (R₀) a₁ a₂) :
    d.NextCost hk.le X l lo D a₁ a₂ 15 (d.normalizedRow hk X x) := by
  obtain ⟨U,Z,hU,hZ,hz⟩ := d.loose_local hk x hu (pow_nonneg s.pos.le D) hn hm he b h
  refine ⟨U,Z,?_,hZ,hz⟩
  have hh : Real.exp (-16*A) ≤ Real.exp (-15*A) := Real.exp_le_exp.mpr (by linarith only [s.pos])
  unfold Bill at hU ⊢
  simp only [one_mul] at hU ⊢
  exact Allowance.mono hU le_rfl le_rfl hh hh

end Board
end Gauge
end Critical.Shield.Method.Vary

import Critical.SpatialRestartEntry
import Critical.SpatialTotalPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartPulseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartPulseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "ν" => (volume : Measure UnitTorus)

def probeConstant : ℝ :=
  max Reading.pulseCost (32^2*exists_physicalHeatVector_norm_le_inverse.choose^2)

theorem probeConstant_nonneg : 0 ≤ probeConstant :=
  Reading.pulseCost_nn.trans (le_max_left _ _)

def pulseUnit (a : Contact (ℕ → Ω) β) (x : UnitTorus) :=
  (a.S:ℂ) • Reading.pulse a x

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_unit_norm (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖pulseUnit a x‖ ≤ probeConstant := by
  have hs := a.positive
  rw [pulseUnit,_root_.norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le,mul_comm,
      ← le_div_iff₀ hs]
  exact (Reading.pulse_budget a hu x).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) hs.le)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_unit_sup (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖pulseUnit a x y‖ ≤ probeConstant/a.S := by
  have hs := a.positive
  let t := a.S/32
  have ht : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; linarith
  let T := torusFourierHeat (L:=1) t ht.le
  let K := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ K := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  let f := physicalHeatVector (L:=1) ht
  have hb (y : UnitTorus) : ‖f y‖ ≤ K*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hr y
  have hm : pulseUnit a x = T ((a.S:ℂ) • f x) := by
    rw [map_smul,show T (f x) = physicalHeatVector (add_pos ht ht) x from
      physicalHeatVector_add ht ht x]
    unfold pulseUnit Reading.pulse
    congr 3
    unfold t
    ring
  rw [hm]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht ((a.S:ℂ) • f x)] with y hy
  change T _ y = ⟪f y,_⟫_ℂ at hy
  rw [hy]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [_root_.norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  refine (mul_le_mul (hb y) (mul_le_mul_of_nonneg_left (hb x) hs.le)
    (by positivity) (by positivity)).trans ?_
  calc
    _ = 32^2*K^2/a.S := by unfold t; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hs.le

end Board
end Gauge
end Critical.Shield.Method.Vary

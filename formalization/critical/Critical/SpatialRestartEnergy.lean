import Critical.SpatialRestartPulse
import Critical.TangentThermalEnergyLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartEnergySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartEnergyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "rslot" => level s N θ k
local notation "T₀" => (2*(|M*Real.log N|+1))^4

def responsePrice (q : Plan β) (l : ℕ) (C R : ℝ) :=
  8*C + l*(probeConstant/β)*q.setup.M*C*R

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem scaled_cost (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (y : PT)
    (hu : a.S ≤ 1)
    (h : ‖⟪a.G z (pulseUnit a y.1),T (a.G z (pulseUnit a y.2))⟫_ℂ‖ ≤ C*a.S) :
    ‖Reading.jump a z T y‖ ≤ 4*C := by
  have ha := a.positive
  have hb := a.base_pos
  rw [pulseUnit,pulseUnit,map_smul,map_smul,map_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ha.le] at h
  have hh : a.S^3 / a.base^2 ≤ 4*a.S := by
    rw [div_le_iff₀ (sq_pos_of_pos hb)]
    calc
      _ = a.S * a.S^2 := by ring
      _ ≤ a.S * (2*a.base)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (Reading.base_lower a hu) 2) ha.le
      _ = _ := by ring
  rw [Reading.jump,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
    (h.trans_eq (mul_comm C a.S)) ha) (by norm_num)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem line_energy (hk : k ≤ endIndex) (x : UnitTorus) (z : ℕ → Ω)
    (hE : (h₀).EnergyBound (π₀) (rslot) R z)
    (ht : s.grid.t (rslot) ≤ (d.site hk).S)
    (hC : 1 ≤ C) (hR : 0 ≤ R) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (ha : HeatCharge (d.site hk) z s.startTime A C probeConstant)
    (hm : (h₀).frozenNoise (π₀) (rslot) z = (h₀).jointRate (π₀) (rslot) z) :
    ‖d.shortLine hk x z‖ ≤ (T₀) * (4*responsePrice q (rslot) C R) := by
  let a := d.site hk
  have hp := probeConstant_nonneg
  have hβ := q.beta
  have hM := q.setup.nonneg
  have hf : 0 ≤ responsePrice q (rslot) C R := by unfold responsePrice;positivity
  have hs := a.positive
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have hL : (rslot) ≤ s.grid.k := (s.scheduled d.fit d.small hk).bound
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro U he
  refine d.entry_price hk z U x (by positivity) ?_
  intro y _
  have hg (b : UnitTorus) := ha _ (pulse_unit_norm a hu b) (pulse_unit_sup a hu b)
  have he' : ‖a.G z (pulseUnit a y.1)‖ ≤ probeConstant/β*a.S := by
    refine ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 _).trans ?_
    refine (mul_le_mul_of_nonneg_left (pulse_unit_norm a hu y.1)
      (div_pos hs hβ).le).trans_eq ?_
    ring
  have hh := ledger_pair hE hL (Nat.floor_le s.pos.le) hn hs ht hC
    (hg y.1) (hg y.2) he' he.le
  rw [hm] at hh
  exact scaled_cost a z _ y hu hh

end Board
end Gauge
end Critical.Shield.Method.Vary

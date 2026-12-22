import Critical.TangentSlotNearEstimate
import Critical.TangentSlotNearMature
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearExponentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearExponentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearExponentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



/-- An exceptional-set estimate at one earlier fixed readout. The physical
pulse line contains only the calibrated noise response, no trial direction. -/
def PulseSlope (i : ℕ) (price : ℝ) : Prop :=
  ∀ hi : i ≤ endIndex, ∀ p : Ends, ∃ E : Set (ℕ → Ω),
    MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(price+16)*A)) ∧
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe (indices i)), z ∉ E →
      let a := d.site hi
      ‖d.pulseLine a (indices i) z p‖ ≤ Real.exp (A^(θ/4))/a.S^3

theorem earlier_pulse_exponent (hθ : 0 < θ) {κ : ℝ} (hκ : 0 < κ) (o : ℕ) (L : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H : ℝ}, 1 ≤ A → A ≤ 2*N → 0 ≤ H →
      A^o * H + (Real.exp (A^(θ/4)) + 11*L^2)*A^(pausePower o)*H ≤
        Real.exp (κ/12000*N^(θ/2))*H := by
  have hc : 0 < κ/24000 := by positivity
  filter_upwards [gain_power hθ hc (pausePower o) (2+11*L^2),
    eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < θ/4)).eventually
      (eventually_ge_atTop ((2:ℝ)^(θ/4)/(κ/24000)))]
    with N he hn hl A H ha hu hh
  have hN := zero_lt_one.trans_le hn
  have hA := zero_lt_one.trans_le ha
  have h₀' : A^(θ/4) ≤ κ/24000*N^(θ/2) := by
    refine (Real.rpow_le_rpow hA.le hu (by positivity : 0 ≤ θ/4)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN.le,
      show θ/2 = θ/4 + θ/4 by ring,Real.rpow_add hN]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hl) (by positivity)
  have he' := he hA hu (le_refl (N^(θ/2)))
  have hb : (1+(Real.exp (A^(θ/4))+11*L^2)) ≤
      (2+11*L^2)*Real.exp (κ/24000*N^(θ/2)) := by
    have hz : 1 ≤ Real.exp (κ/24000*N^(θ/2)) := Real.one_le_exp_iff.mpr (by positivity)
    linarith only [hz,Real.exp_le_exp.mpr h₀',le_mul_of_one_le_right (sq_nonneg L) hz]
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ hh
  have ho : o ≤ pausePower o := by unfold pausePower;omega
  refine (add_le_add (pow_le_pow_right₀ ha ho) le_rfl).trans ?_
  rw [←one_add_mul]
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hA.le _)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le).trans_eq
    (by rw [←Real.exp_add];congr 1;ring)


end Board
end Gauge
end Critical.Shield.Method.Vary

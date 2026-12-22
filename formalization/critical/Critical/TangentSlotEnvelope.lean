import Critical.TangentSlotChanges
import Critical.TangentSlotStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotEnvelopeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotEnvelopeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



variable {f b : ℕ} {χ u' c' : ℝ} {E : Set (ℕ → Ω)}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_envelope (h : 2 ≤ A) (hj : (j:ℝ)+1 ≤ A)
    (hH : 0 ≤ H) (hχ : A^(oldPower o) ≤ strip χ A) (r : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    σ⁻¹*(((j:ℝ)+1)*(A^(oldPower o)*H+strip χ A*H)) ≤
      strip χ A*(strip χ A*(A^(r+13)*H/σ)) := by
  have ha : 1 ≤ A := by linarith only [h]
  have hc : 1 ≤ strip χ A := (one_le_pow₀ ha).trans hχ
  have hp := zero_le_one.trans hc
  have he : 2*A ≤ A^(r+13) :=
    (show 2*A ≤ A^2 by nlinarith only [h]).trans (pow_le_pow_right₀ ha (by omega))
  calc
    _ ≤ σ⁻¹*(A*(strip χ A*H+strip χ A*H)) := by
      have ha' := zero_le_one.trans ha
      gcongr
    _ = strip χ A*((2*A)*H/σ) := by ring
    _ ≤ strip χ A*(1*(A^(r+13)*H/σ)) := by rw [one_mul]; gcongr
    _ ≤ _ := by
      have ha' := zero_le_one.trans ha
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hp

theorem pulse_exponent (o : ℕ) {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ A in atTop, A^(oldPower o) ≤ strip χ A := by
  have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(oldPower o):ℝ)
    (offsetGain χ/2) (half_pos (offset_pos hχ))
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one)] with A ha
  change A^(↑(oldPower o):ℝ)*Real.exp (-(offsetGain χ/2)*A) ≤ 1 at ha
  rwa [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    one_mul] at ha

theorem stopped_compact (hs : d.DecisionSignals) (hh : d.FrozenSurvey k f n u' χ c' E)
    {z : ℕ → Ω} (hz : z ∉ E) :
    Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (level s N θ k) n (f+2+2*(4*n)) A := by
  intro l hl hl' x
  obtain ⟨F,hF,h⟩ := hh.compact z hz l hl hl' x
  refine ⟨F,hF,fun t ht h₁ y hy hne => h t ht h₁ y hy ?_⟩
  change (h₀).frozenMask t z y ≠ 0
  rw [← hs.mask (ht.trans hl') z]
  exact hne

end Board
end Gauge
end Critical.Shield.Method.Vary

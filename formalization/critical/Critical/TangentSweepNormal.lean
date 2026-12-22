import Critical.TangentSweepTime
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepNormalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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



open Shot.Sparse Alarm.Thermal
variable {k : ℕ}

set_option maxHeartbeats 260000

private theorem sweep_pair {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (T : Op) (f g : H₀) :
    ⟪f,T g⟫_ℂ = ((n^8:ℝ):ℂ)*(((b^2:ℝ):ℂ)*
      ⟪(((n^4*b)⁻¹:ℝ):ℂ) • f,T ((((n^4*b)⁻¹:ℝ):ℂ) • g)⟫_ℂ) := by
  have hp : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hn' : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_pow]
  field_simp
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_normal (hn : 0 < (⌊A⌋₊:ℝ)) {t τ : ℝ}
    (hd : radiusTime t/16 = τ) (ht : 0 < τ)
    (a : Contact (ℕ → Ω) β) (T : Op) (p : Ends) :
    let c₀ := sweepBase A a
    physicalHeatSmoothedKernel ht T p =
      (((⌊A⌋₊:ℝ)^8:ℝ):ℂ)*(((a.base^2:ℝ):ℂ)*⟪warmPulse t c₀ p.1,T (warmPulse t c₀ p.2)⟫_ℂ) := by
  subst τ
  rw [physicalHeatSmoothedKernel]
  exact sweep_pair hn a.base_pos T (physicalHeatVector ht p.1) (physicalHeatVector ht p.2)


end Board
end Gauge
end Critical.Shield.Method.Vary

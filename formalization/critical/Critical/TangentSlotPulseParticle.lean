import Critical.TangentSlotMeasured
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseParticleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseParticleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseParticleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



open Spatial
local notation "ν" => (volume : Measure UnitTorus)

def pulseConst : ℝ := let K := exists_physicalHeatVector_norm_le_inverse.choose
  max (2*Reading.pulseCost) (2*32^2*K^2)

theorem pulse_const_nonneg : 0 ≤ pulseConst := by
  unfold pulseConst
  exact le_trans (by positivity) (le_max_right _ _)

def pulseParticle (a : Contact (ℕ → Ω) β) (x : UnitTorus) : H₀ :=
  ((a.S^2:ℝ):ℂ) • normalPulse a x

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_particle_bound (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖pulseParticle a x‖ ≤ pulseConst := by
  have hs := a.positive
  rw [pulseParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [mul_comm,← le_div_iff₀ (sq_pos_of_pos hs)]
  exact (pulse_norm a hu x).trans (div_le_div_of_nonneg_right
    (le_max_left _ _) (sq_nonneg _))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_particle_sup (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖pulseParticle a x y‖ ≤ pulseConst/a.S := by
  have hs := a.positive
  let t := a.S/32
  have ht : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; linarith
  let T := torusFourierHeat (L:=1) t ht.le
  let k := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ k := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  let f := physicalHeatVector (L:=1) ht
  have hb (y : UnitTorus) : ‖f y‖ ≤ k*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hr y
  have h₁ : T (f x) = physicalHeatVector (warm_pos hs) x := by
    rw [show T (f x) = physicalHeatVector (add_pos ht ht) x from
      physicalHeatVector_add ht ht x]
    congr 2
    unfold t
    ring
  let b := a.S^2*a.base⁻¹
  have hbase := a.base_pos
  have hn : 0 ≤ b := by unfold b; positivity
  have hr' : b ≤ 2*a.S := by
    unfold b
    rw [←div_eq_mul_inv,div_le_iff₀ hbase]
    have hy := mul_le_mul_of_nonneg_left (Reading.base_lower a hu) hs.le
    linarith only [hy]
  have hm : pulseParticle a x = T ((b:ℂ) • f x) := by
    rw [pulseParticle,normalPulse,map_smul,h₁,smul_smul,Complex.ofReal_mul]
  rw [hm]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht ((b:ℂ) • f x)] with y hy
  change T _ y = ⟪f y,_⟫_ℂ at hy
  rw [hy]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hn]
  refine (mul_le_mul (hb y) (mul_le_mul hr' (hb x)
    (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans ?_
  calc
    _ = 2*32^2*k^2/a.S := by unfold t; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hs.le

end Board
end Gauge
end Critical.Shield.Method.Vary

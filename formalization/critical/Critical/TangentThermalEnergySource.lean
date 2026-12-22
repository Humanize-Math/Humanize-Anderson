import Critical.TangentThermalPreopening
import Critical.SpatialTotalPhysical
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalEnergySourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Spatial
local notation "τ" => s.grid.t (i+1)
local notation "ν" => (volume : Measure UnitTorus)
variable {S G : ℝ} {D : ℝ}


def heatConst : ℝ := let K := exists_physicalHeatVector_norm_le_inverse.choose
  max heatPeak (128^3*K^2)

theorem heat_const_nonneg : 0 ≤ heatConst := by
  unfold heatConst
  exact le_trans (by positivity) (le_max_right _ _)

def heatParticle (a : Contact (ℕ → Ω) β) (x : UnitTorus) : H₀ :=
  ((a.S^2:ℝ):ℂ) • Shot.markedSource a x

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem heat_particle_bound (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖heatParticle a x‖ ≤ heatConst := by
  have hs := a.positive
  rw [heatParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [mul_comm,← le_div_iff₀ (sq_pos_of_pos hs)]
  exact (heat_source a hu x).trans (div_le_div_of_nonneg_right
    (le_max_left _ _) (sq_nonneg _))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem heat_particle_sup (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖heatParticle a x y‖ ≤ heatConst/a.S := by
  have hs := a.positive
  let t := a.S/128
  have ht : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; linarith
  let T := torusFourierHeat (L:=1) t ht.le
  let E := hat a.a hs hu
  let k := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ k := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  let f := physicalHeatVector (L:=1) ht
  have hb (y : UnitTorus) : ‖f y‖ ≤ k*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hr y
  have he : T (E (f x)) = E (T (f x)) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext i
    rw [show T = torusFourierHeat (L:=1) t ht.le from rfl,torusFourierHeat_repr,
      show E = hat a.a hs hu from rfl,hat,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,torusFourierHeat_repr,mul_left_comm]
  have h₁ : T (f x) = physicalHeatVector
      (show 0 < a.S/2/32 by positivity) x := by
    rw [show T (f x) = physicalHeatVector (add_pos ht ht) x from
      physicalHeatVector_add ht ht x]
    congr 2
    unfold t
    ring
  have hm : heatParticle a x = T ((a.S:ℂ) • E (f x)) := by
    rw [map_smul,he,h₁,show E = hat a.a hs hu from rfl,Shot.hat_source,smul_smul,
      heatParticle,Complex.ofReal_pow,pow_two]
  rw [hm]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht ((a.S:ℂ) • E (f x))] with y hy
  change T _ y = ⟪f y,_⟫_ℂ at hy
  rw [hy]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  have hv : ‖E (f x)‖ ≤ 128*(k*t⁻¹) :=
    (E.le_of_opNorm_le (hat_norm a.a hs hu) _).trans (mul_le_mul_of_nonneg_left (hb x)
      (by norm_num))
  refine (mul_le_mul (hb y) (mul_le_mul_of_nonneg_left hv hs.le)
    (by positivity) (by positivity)).trans ?_
  calc
    _ = 128^3*k^2/a.S := by unfold t; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hs.le


end Board
end Gauge
end Critical.Shield.Method.Vary

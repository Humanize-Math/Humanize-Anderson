import Critical.TangentSweepTime
import Critical.TangentSlotPulseParticle
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepParticleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance sweepParticleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepParticleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


open Spatial Alarm.Thermal
local notation "ν" => (volume : Measure UnitTorus)

def sweepParticle (a : Contact (ℕ → Ω) β) (u c₀ : ℝ) (x : UnitTorus) : H₀ :=
  ((a.S^2:ℝ):ℂ) • warmPulse u c₀ x

def SweepInput (a : Contact (ℕ → Ω) β) (u c₀ : ℝ) : Prop :=
  radiusTime u ≤ a.S ∧ 0 < c₀ ∧ a.S^2*c₀⁻¹ ≤ 2*(radiusTime u)^2/a.S

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_input {t : ℝ} (hn : 1 ≤ (⌊A⌋₊:ℝ)) (hu : radiusTime t ≤ 1)
    (a : Contact (ℕ → Ω) β) (ht : radiusTime t = a.S) :
    SweepInput a (sweepLog A t) (sweepBase A a) := by
  obtain ⟨hb,ht',_,_⟩ := sweep_lower hn hu a ht
  refine ⟨ht'.trans_eq ht,hb,?_⟩
  have hn' := zero_lt_one.trans_le hn
  have hs := a.positive
  have hp := a.base_pos
  have hbase := Reading.base_lower a (ht.symm.trans_le hu)
  rw [sweep_time hn',ht,sweepBase]
  have hh : a.S^2*((⌊A⌋₊:ℝ)^4*a.base)⁻¹ =
      a.S/((⌊A⌋₊:ℝ)^4*a.base)*a.S := by field_simp; ring
  rw [hh]
  exact (mul_le_mul_of_nonneg_left hbase (by positivity :
    0 ≤ a.S/((⌊A⌋₊:ℝ)^4*a.base))).trans_eq (by field_simp; ring)

variable {u₀ c₀ : ℝ}
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_particle_bound (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1)
    (hd : SweepInput a u₀ c₀) (x : UnitTorus) :
    ‖sweepParticle a u₀ c₀ x‖ ≤ pulseConst := by
  have hs := a.positive
  have ht := Alarm.Mass.pos u₀
  have hc := hd.2.1
  let k := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ k := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  have ht' : 0 < radiusTime u₀/16 := by positivity
  have hl : radiusTime u₀/16 ≤ 1 := by linarith only [hd.1,hu]
  have hv := exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht' hl x
  rw [sweepParticle,warmPulse,smul_smul,norm_smul,←Complex.ofReal_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul hd.2.2 hv (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 2*Reading.pulseCost*(radiusTime u₀/a.S) := by
      unfold Reading.pulseCost; field_simp; ring
    _ ≤ 2*Reading.pulseCost := mul_le_of_le_one_right
      (by change 0 ≤ 2*(16*k); positivity) ((div_le_iff₀ hs).mpr (by rw [one_mul]; exact hd.1))
    _ ≤ pulseConst := le_max_left _ _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_particle_sup (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1)
    (hd : SweepInput a u₀ c₀) (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖sweepParticle a u₀ c₀ x y‖ ≤ pulseConst/a.S := by
  have hs := a.positive
  have hp := Alarm.Mass.pos u₀
  let t := radiusTime u₀/32
  have ht : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; linarith only [hd.1,hu]
  let T := torusFourierHeat (L:=1) t ht.le
  let k := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ k := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  let f := physicalHeatVector (L:=1) ht
  have hb (y : UnitTorus) : ‖f y‖ ≤ k*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hr y
  have h₁ : T (f x) = physicalHeatVector (show 0 < radiusTime u₀/16 by positivity) x := by
    rw [show T (f x) = physicalHeatVector (add_pos ht ht) x from
      physicalHeatVector_add ht ht x]
    congr 2
    unfold t
    ring
  let b := a.S^2*c₀⁻¹
  have hbase := hd.2.1
  have hn : 0 ≤ b := by unfold b; positivity
  have hr' : b ≤ 2*(radiusTime u₀)^2/a.S := hd.2.2
  have hm : sweepParticle a u₀ c₀ x = T ((b:ℂ) • f x) := by
    rw [sweepParticle,warmPulse,map_smul,h₁,smul_smul,Complex.ofReal_mul]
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

import Critical.AnnulusPointBalance
import Critical.AnnulusPointMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 48000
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


def propagationCost (X : TangentV) (j : ℕ) (g : ℝ) :=
  (N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(load₀).D j X + |(load₀).b j X|/g)

def reserve (N H : ℝ) := N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8

structure PointRoute (X : TangentV) (j : ℕ) (g H : ℝ) : Prop where
  free : ∀ (hj : j < endIndex) (x : PT),
    eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (d.propagationCost X j g + reserve N H)
  green : ∀ (hj : j < endIndex) (x : PT),
    eLpNorm (d.transferError hj X x) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal (reserve N H)
  insertion : ∀ (hj : j < endIndex) (x : PT),
    eLpNorm (d.transferJump hj X x) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal (reserve N H)

variable {d}
theorem PointRoute.point (u : d.PointRoute X j g H) (hr : Regime C N θ)
    (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H) (hu : PointRoom N)
    (hc : Reading.charge ≤ C) (hm : d.MeanPass X j g H) : d.PointPass X j g H C := by
  refine ⟨hc,hu.small hr hg hq,?_⟩
  intro hj x
  let f := d.moved hj X x
  let g₁ := d.transferError hj X x
  let g₂ := d.transferJump hj X x
  let q₀ := fun _ : ℕ → Ω => d.meanChange hj X x
  let μ := d.pointLaw (j+1)
  have he : d.residue hj X x = f + g₁ - g₂ - q₀ := funext (d.point_decomposition hj X x)
  have hf := d.moved_meas hj hr X x
  have he₁ := d.error_meas hj hr X x
  have he₂ := d.jump_meas hj hr X x
  have hq₀ : AEStronglyMeasurable q₀ μ := aestronglyMeasurable_const
  have hq₁ : eLpNorm q₀ 128 μ ≤ ENNReal.ofReal (reserve N H) := by
    refine (eLpNorm_mono_measure q₀ (show μ ≤ ν₀ from Measure.restrict_le_self)).trans ?_
    have hb : ∀ᵐ z ∂ν₀, ‖q₀ z‖ ≤ reserve N H := .of_forall fun _ =>
      d.mean_price hj hr hg hq hh hu hm x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  have hp : (1:ℝ≥0∞) ≤ 128 := by norm_num
  have hn := zero_lt_one.trans_le hr.ready.large
  have ht : 0 ≤ reserve N H := by unfold reserve; positivity
  have hs : 0 ≤ d.propagationCost X j g := by
    have hd := (d.reading_nonnegative X j hj.le).1
    unfold propagationCost
    positivity
  rw [he]
  refine (eLpNorm_sub_le ((hf.add he₁).sub he₂) hq₀ hp).trans ?_
  refine (add_le_add (eLpNorm_sub_le (hf.add he₁) he₂ hp) hq₁).trans ?_
  refine (add_le_add (add_le_add (eLpNorm_add_le hf he₁ hp)
    (u.insertion hj x)) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (u.free hj x) (u.green hj x))
    le_rfl) le_rfl).trans_eq ?_
  rw [←ENNReal.ofReal_add (add_nonneg hs ht) ht,
    ←ENNReal.ofReal_add (add_nonneg (add_nonneg hs ht) ht) ht,
    ←ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hs ht) ht) ht) ht]
  congr 1
  unfold reserve propagationCost centeredPrice
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

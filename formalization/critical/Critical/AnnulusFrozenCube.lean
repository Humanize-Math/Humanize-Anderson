import Critical.AnnulusEvenSection
import Critical.AnnulusFrozenSlices
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenCubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



attribute [local fun_prop] continuous_physicalHeatVector

theorem cube_average (hj : j ≤ endIndex) (X : TangentV) {D : ℝ}
    (ht : Even.Capped ν₀ 128 (d.current hj hj X) D) (u : UnitTorus) :
    let a := d.site hj
    let T := d.current hj hj X
    let p := s.scheduled d.fit d.small hj
    Even.Bound (d.pointLaw j) 128
      (fun z => p.cubeIntegral (h₀) (rad j) (M*Real.log N) (T z - ∫ b, T b ∂ν₀) u)
      ((2*(|M*Real.log N|+1))^4*(2 * (load₀).D j X + Real.sqrt ((ν₀).real ((h₀).safe (level s N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D))) := by
  intro a T p
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  let c := Shot.cube (rad j) (M*Real.log N) u
  let ℓ := M*Real.log N
  let V := ∫ b, T b ∂ν₀
  let f (z : Op × (PT)) := (p.cubeEntry (h₀) (z.1 - V) z.2).re
  let F (z : (ℕ → Ω) × (PT)) := f (T z.1,z.2)
  have hf : Continuous f := by
    unfold f Shot.cubeEntry physicalHeatSmoothedKernel
    fun_prop
  have hm (ν : Measure (PT)) (hν : IsProbabilityMeasure ν) :
      AEStronglyMeasurable F ((d.pointLaw j).prod ν) := by
    have hh := (d.row_mem hj X).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=ν))
    have he := (hf.comp_aestronglyMeasurable
      (hh.prodMk measurable_snd.aestronglyMeasurable))
    exact he
  letI : IsFiniteMeasure (d.pointLaw j) := by unfold pointLaw; infer_instance
  have hi := d.center_128 hj X (u,u) ht
  have hz := Even.Bound.set_average (ρ:=volume) (by decide : 128 ≠ (0:ℕ)) hi.pos hm
    (fun t => (d.center_128 hj X t ht).major (d.center_128 hj X t ht).measured.re
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _))) c
  have hp := d.fit.pos hj
  have hv := hz.scale ((rad j ^ 8)⁻¹)
  have he : ‖(rad j ^ 8)⁻¹‖ * (volume.real c *
      (2*(load₀).D j X + Real.sqrt ((ν₀).real ((h₀).safe (level s N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D))) ≤
      (2*(|M*Real.log N|+1))^4*(2*(load₀).D j X +
        Real.sqrt ((ν₀).real ((h₀).safe (level s N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D)) := by
    rw [Real.norm_of_nonneg (by positivity),←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hi.pos
    rw [inv_mul_le_iff₀ (by positivity)]
    exact Shot.cube_volume hp ℓ u
  simpa only [F,f,V,c,Shot.cubeIntegral,smul_eq_mul] using hv.mono he

end Board
end Gauge
end Critical.Shield.Method.Vary


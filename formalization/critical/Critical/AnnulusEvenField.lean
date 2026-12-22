import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem row_mem (hj : j ≤ endIndex) (X : TangentV) :
    AEStronglyMeasurable (d.current hj hj X) (d.pointLaw j) := by
  let p := s.scheduled d.fit d.small hj
  let Y := d.U hj X (level s N θ j)
  have hu : MemLp Y ((128:ℕ):ℝ≥0∞) ((ν₀).restrict ((h₀).safe (level s N θ j))) := by
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]
    exact d.U_mem hj X p.bound
  exact (p.blockRow_mem (h₀) (a:=(r₀)) (X:=X) d.room (by decide : (128:ℕ) ≠ 0) hu).1

theorem entry_128 (hj : j ≤ endIndex) (X : TangentV) (x : PT) :
    Even.Bound (d.pointLaw j) 128 (d.sampleEntry hj X x) ((load₀).D j X) := by
  rw [d.reading_charge j hj]
  refine ⟨d.charge_nn hj X,d.entry_meas hj X x,?_⟩
  rw [charge, ENNReal.ofReal_toReal (d.charge_finite hj X),Shot.blockNorm]
  norm_num only [Nat.cast_ofNat]
  refine le_iSup_of_le x ?_
  exact le_rfl

theorem center_128 (hj : j ≤ endIndex) (X : TangentV) (x : PT) {D : ℝ}
    (ht : Even.Capped ν₀ 128 (d.current hj hj X) D) :
    let a := d.site hj
    let T := d.current hj hj X
    Even.Bound (d.pointLaw j) 128
      (fun z => Reading.report a.positive (T z - ∫ b, T b ∂ν₀) x)
      (2 * (load₀).D j X + Real.sqrt ((ν₀).real ((h₀).safe (level s N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D)) := by
  intro a T
  let p := s.scheduled d.fit d.small hj
  let g (U : Op) := Reading.report a.positive U x
  have he := d.entry_128 hj X x
  have hu : a.S ≤ 1 := under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hc := Reading.report_bound.choose_spec.1
  have ha := a.positive
  have hh : Even.Capped ν₀ 128 (d.sampleEntry hj X x) (Reading.report_bound.choose*a.S*D) :=
    ht.weighted (by positivity) (.of_forall fun z =>
      Reading.report_bound.choose_spec.2 ha hu (T z) x)
  have hm := hh.safe_mean ((h₀).safe_meas p.bound) he
  have hn : ‖g (∫ b, T b ∂ν₀)‖ ≤ (load₀).D j X +
      Real.sqrt ((ν₀).real ((h₀).safe (level s N θ j))ᶜ) * (Reading.report_bound.choose*a.S*D) := by
    by_cases hi : Integrable T ν₀
    · change ‖p.cubeEntry (h₀) (∫ b, T b ∂ν₀) x‖ ≤ _
      rw [p.cubeEntry_mean (h₀) _ hi]
      exact hm
    rw [integral_undef hi]
    simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
      inner_zero_right,mul_zero,norm_zero]
    exact (norm_nonneg _).trans hm
  have hz := (Even.Bound.constant (μ:=ν₀) (p:=128) hn).mono_measure
    (Measure.restrict_le_self (s:=(h₀).safe (level s N θ j)))
  convert he.sub hz (by decide) using 1
  case h.e'_8 => ring
  funext z
  change g (T z - _) = g (T z) - g _
  simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

end Board
end Gauge
end Critical.Shield.Method.Vary


import Critical.AnnulusPointDecompose

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointMeasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance annularPointSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 74000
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


include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem level_le {i : ℕ} (hj : j ≤ endIndex) (hi : i ≤ j) (hr : Regime C N θ) :
    level s N θ i ≤ level s N θ j := by
  refine s.grid.first_le ((Real.log_le_log (d.fit.pos (hi.trans hj)) ?_).trans
    (s.scheduled d.fit d.small hj).arc.2)
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih (Nat.le_of_succ_le hj)).trans ?_
    have h₁ := (hr.bounds d.fit (show k < endIndex from hj)).1
    exact (one_le_div (d.fit.pos (Nat.le_of_succ_le hj))).mp
      (le_trans (by norm_num : (1:ℝ) ≤ 16) h₁)

theorem current_mem {k : ℕ} (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    MemLp (d.current hj hk X) 128 (d.pointLaw j) := by
  let p := s.scheduled d.fit d.small hj
  let Y := d.U hk X (level s N θ j)
  have hu : MemLp Y ((128:ℕ):ℝ≥0∞) ((ν₀).restrict ((h₀).safe (level s N θ j))) := by
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]
    exact d.U_mem hk X p.bound
  have hh := p.blockRow_mem (h₀) (a:=(r₀)) (X:=X) d.room (by decide : (128:ℕ) ≠ 0) hu
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hh
  exact hh

theorem carried_meas (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) :
    AEStronglyMeasurable (d.current (k:=j+1) hj.le hj X) (d.pointLaw (j+1)) :=
  (d.current_mem hj.le hj X).1.mono_measure
    (Measure.restrict_mono (Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr)) le_rfl)

private theorem moved_continuous (c d : ℂ) (u v : UnitTorusL2) (M P₀ : Op) :
    Continuous (fun T => c * ⟪u,(d • (M * (T - P₀) * M)) v⟫_ℂ) := by
  fun_prop

theorem moved_meas (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) (x : PT) :
    AEStronglyMeasurable (d.moved hj X x) (d.pointLaw (j+1)) := by
  let a := d.site (j:=j+1) hj
  let b := d.site hj.le
  let P₀ := Reading.projected (d.seedEntry hj.le X)
  let f (T : Op) := Reading.report a.positive (Reading.carry a b (T - P₀)) x
  have hf : Continuous f := by
    unfold f Reading.carry Reading.report physicalHeatSmoothedKernel
    exact moved_continuous _ _ _ _ _ _
  exact hf.comp_aestronglyMeasurable (d.carried_meas hj hr X)

open Reading in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem returned_meas (a b : Contact (ℕ → Ω) β) (f : UnitTorusL2) :
    Measurable (fun z => Shot.returned a b z f) := by
  let E := a.a.L a.s - b.a.L b.s
  have hm : Measurable (fun z => a.G z f) :=
    a.measurable.apply_continuousLinearMap f
  have hi : ∀ u : UnitTorusL2, Measurable (fun z => Shot.increment a b z u) := by
    intro u
    have ha : Measurable (fun z => (a.b.V z u : UnitTorusL2)) := a.b.meas u
    exact (ha.sub (b.b.meas u)).add (measurable_const (a:=E u))
  exact measurable_const.sub (measurable_operator_apply_random _ hi hm)

private theorem drift_continuous (c : ℂ) (u v : UnitTorusL2) :
    Continuous (fun p : Op × UnitTorusL2 × UnitTorusL2 =>
      c * (⟪p.2.1-u,p.1 p.2.2⟫_ℂ + ⟪u,p.1 (p.2.2-v)⟫_ℂ)) := by
  fun_prop

open Reading in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem drift_meas (a b : Contact (ℕ → Ω) β) (x : PT)
    {μ : Measure (ℕ → Ω)} {T : (ℕ → Ω) → Op} (ht : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun z => Reading.drift a b z (T z) x) μ := by
  let f (p : Op × UnitTorusL2 × UnitTorusL2) :=
    ((a.S^3 * (b.base / a.base)^2:ℝ):ℂ) * (
     ⟪p.2.1 - bridge a b (Reading.pulse a x.1),p.1 p.2.2⟫_ℂ +
     ⟪bridge a b (Reading.pulse a x.1),p.1 (p.2.2 - bridge a b (Reading.pulse a x.2))⟫_ℂ)
  have hf : Continuous f := drift_continuous _ _ _
  have he := hf.comp_aestronglyMeasurable (ht.prodMk
    ((returned_meas a b (Reading.pulse a x.1)).prodMk
      (returned_meas a b (Reading.pulse a x.2))).aestronglyMeasurable)
  simp only [f, Function.comp_def, Reading.drift, Reading.slip] at he ⊢
  with_reducible exact he

theorem error_meas (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) (x : PT) :
    AEStronglyMeasurable (d.transferError hj X x) (d.pointLaw (j+1)) :=
  drift_meas (d.site (j:=j+1) hj) (d.site hj.le) x (d.carried_meas hj hr X)

theorem jump_meas (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) (x : PT) :
    AEStronglyMeasurable (d.transferJump hj X x) (d.pointLaw (j+1)) := by
  have he : d.transferJump hj X x = d.moved hj X x + d.transferError hj X x -
      (d.residue hj X x + fun _ => d.meanChange hj X x) := by
    funext z
    simp only [Pi.sub_apply,Pi.add_apply,point_decomposition]
    abel
  rw [he]
  exact ((d.moved_meas hj hr X x).add (d.error_meas hj hr X x)).sub
    ((d.residue_meas hj X x).add aestronglyMeasurable_const)

end Board
end Gauge
end Critical.Shield.Method.Vary

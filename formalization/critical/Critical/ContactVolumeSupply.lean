import Critical.ContactEighthSupply
import Critical.AlarmEndCumulant
import Critical.ContactVolumePair

/-! On every arc the physical tensors agree at all orders after
restoring the constant Gaussian. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol



open Alarm.Mass Alarm.Mass.Force

theorem physical_tensor {I : Type} [Fintype I] (u : SectionAt r) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.physicalContact W φ q p r h u ht hp hd
    tensor (I := I) (Seed.product P : Measure (ℕ → Ω)) y.field (-y.s) =
      tensor (supply P) (courseField a u.k (-u.s)) (-u.s) := by
  classical
  intro a y
  funext z
  unfold tensor physicalHeatCumulant uvOrderedCumulant
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro b _
  let F (A : UnitTorusOperator) :=
    ∏ i : UVDependentBlock d b,
      physicalHeatSmoothedKernel (peeling (-u.s)) A (z (i.1,false),z (i.1,true))
  refine (m.field_ident W φ q p r h ht hp hd u x F ?_).integral_eq
  intro E _ V hm
  exact Finset.measurable_prod _ fun i _ =>
    (innerSL ℂ (physicalHeatVector (peeling (-u.s)) (z (i.1,false)))).measurable.comp
      (hm (physicalHeatVector (peeling (-u.s)) (z (i.1,true))))

theorem physical_control (u : SectionAt r) :
    Contact.HeatBudget.Controlled (m.physicalContact W φ q p r h u ht hp hd).field := by
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  exact Contact.field_controlled _ (div_nonneg q.setup.bound hh.le)
    (fun z => Alarm.physical_bound W φ m (matrixCube_of_upper p.symm p.cube) h.good.2.1.1
      r ht h hp (point_mass p.size.length p.mass) 0 (restore W z) u.k u.stop)

end Critical.Shield.Method

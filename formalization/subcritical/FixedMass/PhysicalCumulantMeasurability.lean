import FixedMass.PhysicalHeatCumulant

/-! Joint measurability of the literal relative cumulant under the
strong-operator measurability of its random slots. -/

open Function MeasureTheory PAM4D
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [SFinite P]

set_option maxHeartbeats 1500000 in
theorem measurable_physicalHeatCumulant {t : ℝ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (hV : ∀ i f, Measurable (fun ω ↦ V i ω f)) :
    Measurable (physicalHeatCumulant P ht V) := by
  classical
  let Z := I × Bool → UnitTorus
  let Y (i : I) (z : Z × Ω) :=
    physicalHeatSmoothedKernel ht (V i z.2) (z.1 (i,false), z.1 (i,true))
  have hY (i : I) : Measurable (Y i) := by
    let e (z : Z × Ω) := ((z.1 (i,false), z.1 (i,true)), z.2)
    have hE : Measurable e := (((measurable_pi_apply (i,false)).comp measurable_fst).prodMk
      ((measurable_pi_apply (i,true)).comp measurable_fst)).prodMk measurable_snd
    rw [show Y i = (fun z : (UnitTorus × UnitTorus) × Ω ↦
      physicalHeatSmoothedKernel ht (V i z.2) z.1) ∘ e by rfl]
    exact (measurable_physicalHeatKernelField ht (V i) (hV i)).comp hE
  unfold physicalHeatCumulant uvOrderedCumulant
  refine Finset.measurable_sum _ fun p _ ↦ measurable_const.mul ?_
  refine Finset.measurable_prod _ fun b _ ↦ ?_
  have hM : Measurable (fun z : Z × Ω ↦ ∏ i : UVDependentBlock p b, Y i.1 z) :=
    Finset.measurable_prod _ fun i _ ↦ hY i.1
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

theorem measurable_physicalRelativeCumulant {t : ℝ} {ell : ℕ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (e : I × Bool ≃ Fin (ell + 1))
    (hV : ∀ i f, Measurable (fun ω ↦ V i ω f)) :
    Measurable (physicalRelativeCumulant P ht V e) := by
  apply (measurable_physicalHeatCumulant P ht V hV).comp
  refine measurable_pi_lambda (X := fun _ : I × Bool ↦ UnitTorus) _ fun i ↦ ?_
  let j := e i
  change Measurable (fun z : Fin ell → UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z j)
  clear_value j
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · simpa only [Fin.cons_zero] using
      (measurable_const (a := (0 : UnitTorus)) : Measurable (fun _ : Fin ell → UnitTorus ↦ (0 : UnitTorus)))
  · simpa only [Fin.cons_succ] using (measurable_pi_apply l : Measurable (fun z : Fin ell → UnitTorus ↦ z l))

end FixedMass

import FixedMass.PhysicalHeatCumulant
import PAM4D.WilsonEndpointPathRegularity

/-! Continuity in the actual finite array of physical torus endpoints
for operator fields with a common bounded sample envelope. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem continuous_physicalHeatCumulant_of_operator_bound {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) (V : I → Ω → UnitTorusOperator)
    (hV : ∀ i f, Measurable (fun ω ↦ V i ω f)) (hB : ∀ i ω, ‖V i ω‖ ≤ M) :
    Continuous (physicalHeatCumulant P ht V) := by
  let X := I × Bool → UnitTorus
  let Y (i : I) (x : X) (ω : Ω) := physicalHeatSmoothedKernel ht (V i ω) (x (i,false),x (i,true))
  have hC (i : I) (ω : Ω) : Continuous (fun x ↦ Y i x ω) :=
    (continuous_physicalHeatSmoothedKernel ht (V i ω)).comp
      ((continuous_apply (i,false)).prodMk (continuous_apply (i,true)))
  have hYm (i : I) (x : X) : Measurable (Y i x) := by
    change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      ∘ (fun ω : Ω ↦ ((x (i,false),x (i,true)),ω)))
    exact (measurable_physicalHeatKernelField ht (V i) (hV i)).comp (measurable_const.prodMk measurable_id)
  obtain ⟨K,hK,hKB⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hYb (i : I) (x : X) (ω : Ω) : ‖Y i x ω‖ ≤ K*M :=
    (hKB _ _).trans (mul_le_mul_of_nonneg_left (hB i ω) hK)
  apply continuous_iff_continuousOn_univ.mpr
  exact uvOrderedCumulant_continuousOn_of_sample_envelope (P := P) Y
    (B := fun _ ↦ K*M) (fun n ↦ integrable_const ((K*M)^n))
    (fun i ω ↦ (hC i ω).continuousOn) hYm (fun i x _ ω ↦ hYb i x ω)

end FixedMass


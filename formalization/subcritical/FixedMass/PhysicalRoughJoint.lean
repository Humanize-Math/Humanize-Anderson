import FixedMass.PhysicalRoughMoments

/-! Joint measurability of the local supremum in the sample and the
center of the physical ball. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem measurable_physicalRoughKernelSupremum_joint {Ω : Type*} [MeasurableSpace Ω]
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (V : Ω → UnitTorusOperator)
    (hV : Measurable (fun q : Ω × (UnitTorus × UnitTorus) ↦ physicalHeatSmoothedKernel ht (V q.1) q.2)) :
    Measurable (fun q : Ω × UnitTorus ↦ physicalRoughKernelSupremum ht r (V q.1) q.2) := by
  let E : Set (UnitTorus × UnitTorus) := Metric.closedBall (0 : UnitTorus) (2*r) ×ˢ univ
  let D := ↥E
  letI : Nonempty D := ⟨⟨(0,0),Metric.mem_closedBall_self (by positivity),mem_univ _⟩⟩
  let F (q : Ω × UnitTorus) (z : D) : ℝ :=
    physicalRoughKernelEnvelope ht r (V q.1) (q.2+z.1.1) z.1.2
  have hC (q : Ω × UnitTorus) : Continuous (F q) := by
    have h₁ : Continuous (fun z : D ↦ z.1.1) := continuous_fst.comp continuous_subtype_val
    have h₂ : Continuous (fun z : D ↦ z.1.2) := continuous_snd.comp continuous_subtype_val
    have hAdd : Continuous (fun z : D ↦ q.2+z.1.1) := continuous_const.add h₁
    have hPair : Continuous (fun z : D ↦ (q.2+z.1.1,z.1.2)) := hAdd.prodMk h₂
    change Continuous (uncurry (physicalRoughKernelEnvelope ht r (V q.1)) ∘ (fun z : D ↦ (q.2+z.1.1,z.1.2)))
    exact (continuous_physicalRoughKernelEnvelope ht r (V q.1)).comp hPair
  have hM (z : D) : Measurable (fun q ↦ F q z) := by
    have hX : Measurable (fun q : Ω × UnitTorus ↦ q.2+z.1.1) := measurable_snd.add_const _
    let A (q : Ω × UnitTorus) : Ω × (UnitTorus × UnitTorus) := (q.1,q.2+z.1.1,z.1.2)
    have hPair : Measurable (fun q : Ω × UnitTorus ↦ (q.2+z.1.1,z.1.2)) :=
      hX.prodMk (measurable_const : Measurable (fun _ : Ω × UnitTorus ↦ z.1.2))
    have hA : Measurable A := measurable_fst.prodMk hPair
    have hK : Measurable (fun q : Ω × UnitTorus ↦ physicalHeatSmoothedKernel ht (V q.1) (q.2+z.1.1,z.1.2)) := by
      change Measurable ((fun p : Ω × (UnitTorus × UnitTorus) ↦ physicalHeatSmoothedKernel ht (V p.1) p.2) ∘ A)
      exact hV.comp hA
    have hW : Measurable (fun q : Ω × UnitTorus ↦ (1+dist (q.2+z.1.1) z.1.2/r)^16) :=
      (measurable_const.add ((hX.dist measurable_const).div_const r)).pow_const (16 : ℕ)
    change Measurable (fun q : Ω × UnitTorus ↦ (r^6 * (1+dist (q.2+z.1.1) z.1.2/r)^16) *
      ‖physicalHeatSmoothedKernel ht (V q.1) (q.2+z.1.1,z.1.2)‖)
    have hScaled : Measurable (fun q : Ω × UnitTorus ↦ r^6 * (1+dist (q.2+z.1.1) z.1.2/r)^16) :=
      hW.const_mul (r^6)
    exact hScaled.mul hK.norm
  apply measurable_of_Iic
  intro M
  have hSet : (fun q : Ω × UnitTorus ↦ physicalRoughKernelSupremum ht r (V q.1) q.2) ⁻¹' Iic M =
      {q | ∀ z, F q z ≤ M} := by
    ext q
    change physicalRoughKernelSupremum ht r (V q.1) q.2 ≤ M ↔ ∀ z, F q z ≤ M
    rw [physicalRoughKernelSupremum_le_iff ht hr]
    constructor
    · intro h z
      apply h (q.2+z.1.1) _ z.1.2
      have hz := Metric.mem_closedBall.mp z.2.1
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm, show q.2+z.1.1-q.2 = z.1.1 by abel]
      simpa only [dist_zero_right] using hz
    · intro h a ha b
      have hd : a-q.2 ∈ Metric.closedBall (0 : UnitTorus) (2*r) := by
        apply Metric.mem_closedBall.mpr
        simpa only [dist_eq_norm,sub_zero] using Metric.mem_closedBall.mp ha
      have h' := h ⟨(a-q.2,b),hd,mem_univ _⟩
      dsimp only [F] at h'
      rwa [show q.2+(a-q.2) = a by abel] at h'
  rw [hSet]
  exact measurableSet_forall_continuous_le F hC hM M

end FixedMass

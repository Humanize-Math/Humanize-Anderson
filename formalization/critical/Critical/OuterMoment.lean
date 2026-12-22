import Critical.OuterContraction

/-! Second moments of the two vector sources and their images. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {a : Setup Ω} {U Y : Ω → UnitTorusL2} {A B C : ℝ} {μ : Measure Ω}

theorem moment_image (h : Second μ U A) (hm : Measurable Y)
    (hc : ∀ w, ‖Y w‖ ≤ C*‖U w‖) (hb : C^2*A ≤ B) :
    Moment μ B Y := by
  have ht (w) : ‖Y w‖^2 ≤ C^2*‖U w‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc w) 2
  have hi := h.integrable.const_mul (C^2)
  have hy : Integrable (fun w => ‖Y w‖^2) μ := by
    refine hi.mono' (hm.norm.pow_const _).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht w
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hy,
    (integral_mono hy hi ht).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)).trans hb

theorem moment_constant [IsProbabilityMeasure μ] {v : UnitTorusL2} (hv : ‖v‖^2 ≤ B) :
    Moment μ B (fun _ => v) :=
  ⟨memLp_const _,by simpa using hv⟩

namespace Setup
variable {f : UnitTorusL2} (b : Probe f)

omit [MeasurableSpace Ω] in
theorem K_meas : Measurable (fun u => (a.K u : UnitTorusL2)) := by
  simp_rw [← a.kernelOp_eq]
  exact a.kernelOp.continuous.measurable

def bracketLinear (a : Setup Ω) : UnitTorusL2 →ₗ[ℂ] UnitTorusL2 where
  toFun u := a.bracket b (a.K u)
  map_add' u v := by
    have hu : a.K (u+v) = a.K u + a.K v := by
      apply Subtype.ext
      simp only [Submodule.coe_add,← a.kernelOp_eq,map_add]
    have hb (x y) : b.mul (x+y) = b.mul x + b.mul y := by
      apply Subtype.ext
      simp [Probe.mul]
    simp only [hu,bracket,hb,map_add]
    abel
  map_smul' z u := by
    have hu : a.K (z • u) = z • a.K u := by
      apply Subtype.ext
      simp only [Submodule.coe_smul_of_tower,← a.kernelOp_eq,map_smul]
    have hb (x) : b.mul (z • x) = z • b.mul x := by
      apply Subtype.ext
      simp [Probe.mul]
    simp only [hu,bracket,hb,map_smul,smul_sub,RingHom.id_apply]

omit [MeasurableSpace Ω] in
theorem bracket_meas (hc : ∀ u, ‖a.bracket b (a.K u)‖ ≤ C * ‖u‖) :
    Measurable (fun u => a.bracket b (a.K u)) :=
  ((bracketLinear b a).mkContinuous C hc).continuous.measurable

end Setup

end Critical.Trajectory.FirstContact.Outer

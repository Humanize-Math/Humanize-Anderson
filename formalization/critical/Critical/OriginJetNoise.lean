import Critical.OriginJetSplit
import Critical.OriginJetDiagonal

/-! Agreement of the log derivative with a linear combination of
two mollifications of the same sample. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)



include ha

private theorem sum_kernel (u : Range a) (x : UnitTorus) :
    (kernel φ u x : ℂ) = ∑ i ∈ mollifierStencil 4 φ.radius,
      (realMollifierDilation4 u φ.φ (torusRepresentative4 1 x + gridPoint 1 i) : ℂ) := by
  have hx : torusRepresentative4 1 x ∈ periodCell 1 := by
    rw [periodCell_eq_pi zero_lt_one]
    exact mem_pi.mpr fun i _ => by
      simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (x i)).2
  rw [kernel,torusRealMollifier_cast,torusPeriodizedMollifier]
  exact mollifierPeriodize_eq_stencil le_rfl φ.radius_nonneg _
    (fun y hy => by rw [outside φ ha u y hy,Complex.ofReal_zero]) hx

private theorem sum_rate (u v : Range a) (x : UnitTorus) :
    (kernelRate φ u v x : ℂ) = ∑ i ∈ mollifierStencil 4 (φ.radius+3),
      (slope φ u v (torusRepresentative4 1 x + gridPoint 1 i) : ℂ) := by
  have hx : torusRepresentative4 1 x ∈ periodCell 1 := by
    rw [periodCell_eq_pi zero_lt_one]
    exact mem_pi.mpr fun i _ => by
      simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (x i)).2
  rw [kernelRate,torusRealMollifier_cast,torusPeriodizedMollifier]
  exact mollifierPeriodize_eq_stencil le_rfl (show 0 ≤ φ.radius+3 by linarith only [φ.radius_nonneg]) _
    (fun y hy => by rw [slope_zero φ ha u v y (by linarith only [hy]),Complex.ofReal_zero]) hx

variable {φ}
namespace JetSplit
variable (d : JetSplit φ)

theorem kernel_eq (u : Range a) (x : UnitTorus) :
    (-(u:ℝ))*kernelRate φ u u x =
      d.a*kernel d.up u x - d.b*kernel d.down u x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    sum_rate φ ha,sum_kernel d.up ha,sum_kernel d.down ha,d.radius,d.radius',
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,
    jetProfile_diagonal φ ha]
  congr 1
  simp only [realMollifierDilation4,d.value]
  ring

theorem test_eq (u : Range a) (x : UnitTorus) :
    (-(u:ℝ)) • testRate φ ha (u,u,x) =
      d.a • test d.up ha (u,x) - d.b • test d.down ha (u,x) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (d.a • test d.up ha (u,x)) (d.b • test d.down ha (u,x)),
    Lp.coeFn_smul (-(u:ℝ)) (testRate φ ha (u,u,x)),
    Lp.coeFn_smul d.a (test d.up ha (u,x)),Lp.coeFn_smul d.b (test d.down ha (u,x)),
    testRate_apply φ ha (u,u,x),test_apply d.up ha (u,x),test_apply d.down ha (u,x)]
      with z h₀ h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₀,h₁,h₂,h₃,Pi.smul_apply,Pi.sub_apply,h₄,h₅,h₆,smul_eq_mul]
  exact d.kernel_eq ha u (x-z)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) P}
    {Z : Ω → Surface a}

omit ha in
private theorem linear (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (f : RealTorusL2) (c : ℝ) :
    (fun ω => c * W.evaluate f ω) =ᵐ[P] W.evaluate (c • f) := by
  simpa only [Finset.sum_singleton] using W.ae_evaluate_finset_smul ({()} : Finset Unit)
    (fun _ => c) (fun _ => f)

theorem sample_eq (h : Coupled φ W Z) (u : Range a) (hu : a < u) :
    ∀ᵐ ω ∂P, (-(u:ℝ)) • Z ω (u,u) =
      d.a • d.up.sample W u ω - d.b • d.down.sample W u ω := by
  have hh (x : UnitTorus) : ∀ᵐ ω ∂P, ((-(u:ℝ)) • Z ω (u,u)) x =
      (d.a • d.up.sample W u ω - d.b • d.down.sample W u ω) x := by
    have hg := linear W (testRate φ ha (u,u,x)) (-(u:ℝ))
    rw [d.test_eq] at hg
    filter_upwards [hg,h.diagonal ha u hu x,d.up.sample_ae W (ha.trans_le u.property.1) x,
      d.down.sample_ae W (ha.trans_le u.property.1) x,
      linear W (test d.up ha (u,x)) d.a,linear W (test d.down ha (u,x)) d.b,
      W.ae_evaluate_sub (d.a • test d.up ha (u,x)) (d.b • test d.down ha (u,x))]
      with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.smul_apply,h₂,h₃,h₄]
    simp only [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (h₁.trans (h₇.symm.trans (congrArg₂ (·-·) h₅.symm h₆.symm)))
  filter_upwards [ae_all_iff.mpr (fun n => hh (TopologicalSpace.denseSeq UnitTorus n))]
    with ω hw
  exact ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
    ((-(u:ℝ)) • Z ω (u,u)).continuous
    (d.a • d.up.sample W u ω - d.b • d.down.sample W u ω).continuous (funext hw))

end JetSplit
end Critical.Shield.RollingNoise.Six

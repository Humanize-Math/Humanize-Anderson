import Critical.AnnulusGreen

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}

structure Elliptic (v R : Ω → Operator) (K : ℝ) where
  a : Operator
  L : Operator
  unit : ∀ z, IsUnit (denominator a L (v z))
  val : ∀ z, green a L (v z) = R z
  symm : ∀ z f g, ⟪R z f,g⟫_ℂ = ⟪f,R z g⟫_ℂ
  upper : ∀ z, ‖R z‖ ≤ K

def entry (u : UnitTorusL2) : Operator →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ u).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u)).restrictScalars ℝ)

theorem entry_le (u : UnitTorusL2) (T : Operator) :
    ‖entry u T‖ ≤ ‖u‖^2 * ‖T‖ := by
  change ‖(⟪u,T u⟫_ℂ).re‖ ≤ _
  rw [Real.norm_eq_abs]
  exact ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))).trans_eq (by ring)

namespace Elliptic
variable (c : Elliptic v R K) (u : UnitTorusL2) (b r : ℝ)

def read (T : Operator) := r * (entry u (green c.a c.L T) - b)

omit [MeasurableSpace Ω] in
theorem smooth_at (z : Ω) : ContDiffAt ℝ 1 (c.read u b r) (v z) :=
  contDiffAt_const.mul (((entry u).contDiff.contDiffAt.comp (v z)
    (smooth (c.unit z))).sub contDiffAt_const)

omit [MeasurableSpace Ω] in
theorem slope (z : Ω) : HasFDerivAt (c.read u b r) ((-r) • (entry (R z u))) (v z) := by
  have ht := ((entry u).hasFDerivAt.comp (v z)
    ((smooth (c.unit z)).differentiableAt le_rfl).hasFDerivAt).sub_const b
  have hh := ht.const_smul r
  have he : r • ((entry u).comp (fderiv ℝ (green c.a c.L) (v z))) =
      (-r) • entry (R z u) := by
    ext U
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,derivative (c.unit z),c.val,map_neg,smul_neg,neg_smul]
    change -(r • (⟪u,R z (U (R z u))⟫_ℂ).re) = -(r • (⟪R z u,U (R z u)⟫_ℂ).re)
    rw [c.symm]
  rw [he] at hh
  exact hh

include c
omit [MeasurableSpace Ω] in
theorem diff (z z' : Ω) : R z - R z' = R z * (v z'-v z) * R z' := by
  rw [← c.val z,← c.val z']
  exact gap (c.unit z) (c.unit z')

omit [MeasurableSpace Ω] in
theorem lip (z z' : Ω) : ‖R z - R z'‖ ≤ K^2 * ‖v z-v z'‖ := by
  rw [c.diff]
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (c.upper z) (norm_nonneg _)))
    (c.upper z') (norm_nonneg _) ((norm_nonneg _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (c.upper z) (norm_nonneg _))))).trans_eq ?_)
  rw [norm_sub_rev]
  ring


variable {F : Ω → ℝ} {D : Ω → Operator →L[ℝ] ℝ}

omit [MeasurableSpace Ω] in
theorem cost (hu : ‖u‖ = 1) (hd : ∀ z, D z = (-r) • (entry (R z u))) (z : Ω) :
    ‖D z‖ ≤ |r| * K^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro U
  rw [hd,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_neg,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((entry_le _ _).trans ?_) (abs_nonneg _)
  have he := (R z).le_opNorm u
  rw [hu,mul_one] at he
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (he.trans (c.upper z)) 2)
    (norm_nonneg _)

def sensor (hu : ‖u‖ = 1) (hf : ∀ z, F z = r * (entry u (R z)-b))
    (hd : ∀ z, D z = (-r) • (entry (R z u))) : Tangent.Sensor v F D where
  read := c.read u b r
  actual z := by rw [hf,read,c.val]
  smooth := c.smooth_at u b r
  derivative z := by rw [hd];exact c.slope u b r z
  bound := by
    refine ⟨‖r‖*(K+‖b‖),fun z => ?_⟩
    rw [hf,norm_mul]
    have he := entry_le u (R z)
    rw [hu,one_pow,one_mul] at he
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (he.trans (c.upper z)) le_rfl)) (norm_nonneg _)
  lip := by
    refine ⟨⟨‖r‖*K^2,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    rw [dist_eq_norm,dist_eq_norm,read,read,c.val,c.val,← mul_sub,sub_sub_sub_cancel_right,
      ← map_sub,norm_mul,NNReal.coe_mk,mul_assoc]
    have he := entry_le u (R z-R w)
    rw [hu,one_pow,one_mul] at he
    exact mul_le_mul_of_nonneg_left (he.trans (c.lip z w)) (norm_nonneg _)

end Elliptic
end Critical.Shield.Method.Vary.Lens.Annular

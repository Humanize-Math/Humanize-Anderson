import Critical.MeterSlopeKernel

/-! The two-scale tests vary Lipschitz-continuously in the white-noise
Hilbert space, and satisfy the secant identity there. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)


include ha in
theorem kernelRate_cont (u v : Range a) : Continuous (kernelRate φ u v) := by
  obtain ⟨K,hK,h⟩ := kernelRate_space φ ha
  have hc : LipschitzWith ⟨K,hK⟩ (kernelRate φ u v) :=
    lipschitzWith_iff_dist_le_mul.mpr (h u v)
  exact hc.continuous

def testRate (ha : 0 < a) (p : Range a × Domain a) : RealTorusL2 :=
  ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ
    (⟨fun y => kernelRate φ p.1 p.2.1 (p.2.2-y),
      (kernelRate_cont φ ha _ _).comp (continuous_const.sub continuous_id)⟩ : C(UnitTorus,ℝ))

theorem testRate_apply (p : Range a × Domain a) :
    (testRate φ ha p : UnitTorus → ℝ) =ᵐ[volume] fun y => kernelRate φ p.1 p.2.1 (p.2.2-y) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) _

theorem testRate_lip : ∃ K : ℝ, 0 ≤ K ∧
    ∀ p q : Range a × Domain a, ‖testRate φ ha p - testRate φ ha q‖ ≤ K * dist p q := by
  obtain ⟨A,hA,h⟩ := kernelRate_scale φ ha
  obtain ⟨B,hB,g⟩ := kernelRate_space φ ha
  let V := (measureUnivNNReal (volume : Measure UnitTorus) : ℝ) ^ ((2:ℝ≥0∞).toReal)⁻¹
  refine ⟨V*(A*2+B),by unfold V; positivity,fun p q => ?_⟩
  rw [mul_assoc]
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [Lp.coeFn_sub (testRate φ ha p) (testRate φ ha q),testRate_apply φ ha p,
    testRate_apply φ ha q] with y hy hp hq
  rw [hy,Pi.sub_apply,hp,hq,← dist_eq_norm,add_mul,mul_assoc]
  refine (dist_triangle _ (kernelRate φ q.1 q.2.1 (p.2.2-y)) _).trans (add_le_add ?_ ?_)
  · refine (h p.1 p.2.1 q.1 q.2.1 _).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [two_mul]
    exact add_le_add (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  · refine (g _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [dist_sub_right]
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem testRate_eq (u v : Range a) (x : UnitTorus) :
    ((u:ℝ)-v) • testRate φ ha (u,v,x) = test φ ha (u,x) - test φ ha (v,x) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (test φ ha (u,x)) (test φ ha (v,x)),
    Lp.coeFn_smul ((u:ℝ)-v) (testRate φ ha (u,v,x)),testRate_apply φ ha (u,v,x),
    test_apply φ ha (u,x),test_apply φ ha (v,x)] with z h₀ h₁ h₂ h₃ h₄
  rw [h₀,h₁,Pi.sub_apply,Pi.smul_apply,h₂,h₃,h₄,smul_eq_mul]
  exact kernelRate_eq φ ha u v (x-z)

end Critical.Shield.RollingNoise.Six

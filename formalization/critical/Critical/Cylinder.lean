import Critical.Physical

/-! A common finite Fourier truncation of a bounded Lipschitz test
for two endpoint laws. Both the projection and its factorization
through a finite dimensional real space are contractions. -/
noncomputable section
namespace Critical.RealAxis
open Filter MeasureTheory Topology
open scoped ENNReal
set_option maxHeartbeats 850000

structure Cylindrical (g : Fourier → ℝ) : Prop where
  bound : ∀ z, |g z| ≤ 1
  lip : ∀ z w, |g z - g w| ≤ dist z w
  finite : ∃ J : Finset Mode, ∀ x y : Fourier, (∀ k ∈ J, x k = y k) → g x = g y

namespace Cylindrical

theorem continuous {g : Fourier → ℝ} (h : Cylindrical g) : Continuous g := by
  have hl : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.lip x y
  exact hl.continuous

variable (J : Finset Mode)

private def truncateLinear : Fourier →ₗ[ℝ] Fourier where
  toFun x := ∑ k ∈ J, lp.single 2 k (x k)
  map_add' x y := by
    simp only [lp.coeFn_add,Pi.add_apply,lp.single_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [lp.coeFn_smul,Pi.smul_apply,lp.single_smul,Finset.smul_sum,RingHom.id_apply]

private theorem truncate_norm (x : Fourier) : ‖truncateLinear J x‖ ≤ ‖x‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
  change ‖∑ k ∈ J, (lp.single 2 k (x k) : Fourier)‖ ^ (2:ℝ≥0∞).toReal ≤ _
  rw [lp.norm_sum_single hp,lp.norm_rpow_eq_tsum hp x]
  exact ((lp.memℓp x).summable hp).sum_le_tsum J
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

def project : Fourier →L[ℝ] Fourier :=
  (truncateLinear J).mkContinuous 1 fun x => by rw [one_mul]; exact truncate_norm J x

theorem project_dist (x y : Fourier) : dist (project J x) (project J y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact truncate_norm J _

theorem project_apply (x : Fourier) (k : Mode) :
    project J x k = if k ∈ J then x k else 0 := by
  change (∑ i ∈ J, (lp.single 2 i (x i) : Fourier)) k = _
  simp only [lp.coeFn_single,lp.coeFn_sum,Finset.sum_apply,Finset.sum_pi_single]

theorem project_eq {x y : Fourier} (h : ∀ k ∈ J, x k = y k) :
    project J x = project J y := by
  ext k
  rw [project_apply,project_apply]
  by_cases hk : k ∈ J
  · rw [if_pos hk,if_pos hk,h k hk]
  · rw [if_neg hk,if_neg hk]

private def supported : Submodule ℝ Fourier where
  carrier := {x | ∀ k ∉ J, x k = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy k hk := by
    rw [lp.coeFn_add,Pi.add_apply,hx k hk,hy k hk,add_zero]
  smul_mem' c x hx k hk := by
    rw [lp.coeFn_smul,Pi.smul_apply,hx k hk,smul_zero]

private theorem supported_finite : FiniteDimensional ℝ (supported J) := by
  let L : (supported J) →ₗ[ℝ] (J → ℂ) :=
    { toFun := fun x k => (x:Fourier) k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective L
  intro x y he
  apply Subtype.ext
  ext k
  by_cases hk : k ∈ J
  · exact congrFun he ⟨k,hk⟩
  · exact (x.property k hk).trans (y.property k hk).symm

/-- The factor remains a finite-mode map after postcomposition with
a smooth function on E. -/
theorem decompose_fin {g : Fourier → ℝ} (h : Cylindrical g) :
    ∃ (E : Submodule ℝ Fourier) (_ : FiniteDimensional ℝ E) (P : Fourier →L[ℝ] E),
      (∀ x y, dist (P x) (P y) ≤ dist x y) ∧ (∀ x, g (P x) = g x) ∧
      (∃ J : Finset Mode, ∀ x y : Fourier, (∀ k ∈ J, x k = y k) → P x = P y) := by
  obtain ⟨S,hs⟩ := h.finite
  have hm (x : Fourier) : project S x ∈ supported S := by
    intro k hk
    rw [project_apply,if_neg hk]
  refine ⟨supported S,supported_finite S,(project S).codRestrict (supported S) hm,
    project_dist S,?_,S,?_⟩
  · intro x
    exact hs (project S x) x (fun k hk => by rw [project_apply,if_pos hk])
  · intro x y he
    exact Subtype.ext (project_eq S he)

theorem decompose {g : Fourier → ℝ} (h : Cylindrical g) :
    ∃ (E : Submodule ℝ Fourier) (_ : FiniteDimensional ℝ E) (P : Fourier →L[ℝ] E),
      (∀ x y, dist (P x) (P y) ≤ dist x y) ∧ (∀ x, g (P x) = g x) := by
  obtain ⟨E,hE,P,hP,he,_⟩ := h.decompose_fin
  exact ⟨E,hE,P,hP,he⟩

private theorem integral_limit (μ : Law) (f : Fourier → ℝ) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ 1) :
    Tendsto (fun S : Finset Mode => ∫ z, f (project S z) ∂(μ : Measure Fourier)) atTop
      (𝓝 (∫ z, f z ∂(μ : Measure Fourier))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun S => (hf.comp (project S).continuous).aestronglyMeasurable)
    (Eventually.of_forall fun S => Eventually.of_forall fun x => ?_) (integrable_const _) ?_
  · simpa only [Real.norm_eq_abs] using hb (project S x)
  · refine Eventually.of_forall fun x => ?_
    have ht : Tendsto (fun S : Finset Mode => project S x) atTop (𝓝 x) :=
      lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x
    exact (hf.tendsto x).comp ht

end Cylindrical

theorem cylinder_pair (μ ν : Law) (f : Fourier → ℝ) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ 1) (hl : ∀ z w, |f z - f w| ≤ dist z w) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Fourier → ℝ, Cylindrical g ∧
      |(∫ z, f z ∂(μ : Measure Fourier)) - ∫ z, g z ∂(μ : Measure Fourier)| ≤ ε ∧
      |(∫ z, f z ∂(ν : Measure Fourier)) - ∫ z, g z ∂(ν : Measure Fourier)| ≤ ε := by
  have h (ρ : Law) := Metric.tendsto_nhds.mp (Cylindrical.integral_limit ρ f hf hb) ε he
  obtain ⟨S,hμ,hν⟩ := ((h μ).and (h ν)).exists
  refine ⟨fun z => f (Cylindrical.project S z),⟨fun _ => hb _,fun x y =>
    (hl _ _).trans (Cylindrical.project_dist S x y),
    S,fun _ _ he => congrArg f (Cylindrical.project_eq S he)⟩,?_,?_⟩
  · rw [← Real.dist_eq,dist_comm]
    exact hμ.le
  · rw [← Real.dist_eq,dist_comm]
    exact hν.le

end Critical.RealAxis

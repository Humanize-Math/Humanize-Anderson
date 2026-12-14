import FixedMass.TalentiCube
import FixedMass.TalentiRadial

/-! Passage from the two finite cubes to the sharp Sobolev inequality
for compactly supported smooth functions on four-dimensional space. -/

open Filter Function MeasureTheory PAM4D Set
open scoped Topology

noncomputable section
namespace FixedMass

private theorem talentiBox_of_norm_le {R : ℝ} {x : Coordinates 4} (hx : ‖x‖ ≤ R) :
    x ∈ talentiBox 4 R := by
  intro i _
  exact abs_le.mp ((show |x i| ≤ ‖x‖ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i).trans hx)

private theorem tendsto_talentiCube_integral {f : Coordinates 4 → ℝ} (hf : Integrable f) :
    Tendsto (fun S ↦ ∫ y, f y ∂talentiCube 4 S) atTop (𝓝 (∫ y, f y)) := by
  have hmono : Monotone (talentiBox 4) := by
    intro S T h x hx i hi
    exact ⟨(neg_le_neg h).trans (hx i hi).1, (hx i hi).2.trans h⟩
  have hfull : (⋃ S, talentiBox 4 S) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨‖x‖,talentiBox_of_norm_le le_rfl⟩
  have h := tendsto_setIntegral_of_monotone
    (fun S ↦ (talentiBox_compact 4 S).measurableSet) hmono hf.integrableOn
  rw [hfull, setIntegral_univ] at h
  exact h

private theorem talentiV_four_limit {u : Coordinates 4 → ℝ} {R : ℝ} (hu : Continuous u)
    (hs : ∀ x, R ≤ ‖x‖ → u x = 0) :
    Tendsto (fun a ↦ ∫ x, talentiV u a x ^ 4 ∂talentiCube 4 R)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, u x ^ 4)) := by
  have hc : Continuous (fun a ↦ ∫ x, talentiV u a x ^ 4 ∂talentiCube 4 R) := by
    apply continuous_parametric_integral_of_continuous
      (f := fun a x ↦ talentiV u a x ^ 4) _ (talentiBox_compact 4 R)
    unfold uncurry talentiV
    fun_prop
  have hzero : (∫ x, talentiV u 0 x ^ 4 ∂talentiCube 4 R) = ∫ x, u x ^ 4 := by
    have heq : ∀ x, talentiV u 0 x ^ 4 = u x ^ 4 := by
      intro x
      simp only [talentiV, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
    simp_rw [heq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hs x (le_of_not_ge (fun h ↦ hx (talentiBox_of_norm_le h)))]
    norm_num
  rw [← hzero]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private def talentiForm (A B J : ℝ) : ℝ :=
  4 * (Real.sqrt (Real.sqrt (B / A)))^2 * (A/B * (J + 3*B))

private theorem talentiForm_on_target_cube (h : TalentiBoxBound)
    {u : Coordinates 4 → ℝ} {R S : ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hR : 0 < R) (hs : ∀ x, R ≤ ‖x‖ → u x = 0)
    (hA : 0 < ∫ x, u x ^ 4) (hS : 0 < S) :
    talentiForm (∫ x, u x ^ 4) (∫ y, (talentiWeight y ^ 4)⁻¹ ∂talentiCube 4 S)
      (∫ y, (talentiWeight y ^ 3)⁻¹ ∂talentiCube 4 S) ≤ 3 * gradientEnergy4 (talentiPartial u) := by
  let A (a : ℝ) := ∫ x, talentiV u a x ^ 4 ∂talentiCube 4 R
  let B := ∫ y, (talentiWeight y ^ 4)⁻¹ ∂talentiCube 4 S
  let J := ∫ y, (talentiWeight y ^ 3)⁻¹ ∂talentiCube 4 S
  let E := 3 * gradientEnergy4 (talentiPartial u)
  let M := ∫ _ : Coordinates 3, (1:ℝ) ∂talentiCube 3 R
  let r (a : ℝ) := Real.sqrt (Real.sqrt (B / A a))
  have hmass : Tendsto A (𝓝[>] 0) (𝓝 (∫ x, u x ^ 4)) :=
    talentiV_four_limit hu.continuous hs
  have hr : Tendsto r (𝓝[>] 0) (𝓝 (Real.sqrt (Real.sqrt (B / (∫ x, u x ^ 4))))) :=
    (tendsto_const_nhds.div hmass hA.ne').sqrt.sqrt
  have hL : Tendsto (fun a ↦ talentiForm (A a) B J) (𝓝[>] 0)
      (𝓝 (talentiForm (∫ x, u x ^ 4) B J)) :=
    ((hr.pow 2).const_mul 4).mul ((hmass.div_const B).mul_const (J+3*B))
  have hpos : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hRhs : Tendsto (fun a ↦ 32*r a*S*a^3*M + E) (𝓝[>] 0) (𝓝 E) := by
    simpa using (((((hr.const_mul 32).mul_const S).mul (hpos.pow 3)).mul_const M).add_const E)
  apply le_of_tendsto_of_tendsto hL hRhs
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with a ha
  exact h hR hS ha hu hs

private theorem talentiForm_full {A : ℝ} (hA : 0 < A) :
    talentiForm A (Real.pi ^ 2 / 6) (Real.pi ^ 2 / 2) =
      3 * (Real.sqrt sobolevSq * Real.sqrt A) := by
  unfold talentiForm sobolevSq
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow (3:ℝ),
    mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt hA.le]
  have hp := Real.pi_pos
  field_simp
  ring

/-- First remove the positive regularization at fixed source and target
radii. Then exhaust the target space and evaluate the sharp constant. -/
theorem talentiSmooth_of_box (h : TalentiBoxBound) : TalentiSmooth4 := by
  intro u hu hcompact
  have hA₀ : 0 ≤ ∫ x, u x ^ 4 := integral_nonneg fun x ↦ by positivity
  rcases hA₀.eq_or_lt with hzero | hA
  · rw [← hzero,Real.sqrt_zero,mul_zero]
    exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  obtain ⟨R,hR,hsub⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : Coordinates 4)
  have hs : ∀ x, R ≤ ‖x‖ → u x = 0 := by
    intro x hx
    by_contra hn
    have hb := Metric.mem_ball.mp (hsub (subset_closure (show x ∈ support u from hn)))
    rw [dist_zero_right] at hb
    exact not_lt_of_ge hx hb
  let A := ∫ x, u x ^ 4
  let B (S : ℝ) := ∫ y, (talentiWeight y ^ 4)⁻¹ ∂talentiCube 4 S
  let J (S : ℝ) := ∫ y, (talentiWeight y ^ 3)⁻¹ ∂talentiCube 4 S
  have hB : Tendsto B atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    talentiWeight_four.2 ▸ tendsto_talentiCube_integral talentiWeight_four.1
  have hJ : Tendsto J atTop (𝓝 (Real.pi ^ 2 / 2)) :=
    talentiWeight_three.2 ▸ tendsto_talentiCube_integral talentiWeight_three.1
  have hL : Tendsto (fun S ↦ talentiForm A (B S) (J S)) atTop
      (𝓝 (talentiForm A (Real.pi ^ 2 / 6) (Real.pi ^ 2 / 2))) :=
    (((hB.div_const A).sqrt.sqrt.pow 2).const_mul 4).mul
      ((tendsto_const_nhds.div hB (by positivity)).mul (hJ.add (hB.const_mul 3)))
  have hfull : talentiForm A (Real.pi ^ 2 / 6) (Real.pi ^ 2 / 2) ≤
      3 * gradientEnergy4 (talentiPartial u) :=
    le_of_tendsto hL ((eventually_gt_atTop (0 : ℝ)).mono fun S hS ↦
      talentiForm_on_target_cube h hu hR hs hA hS)
  rw [talentiForm_full (A := A) hA] at hfull
  exact le_of_mul_le_mul_left hfull (by norm_num : (0:ℝ) < 3)

end FixedMass

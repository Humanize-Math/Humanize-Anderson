import FixedMass.RareKatoLimit
import FixedMass.RareL2TestConvergence

/-! Passing the smooth mollified inequalities to the distributional
modulus inequality for an L² solution. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem exists_rareWeakPDETest_bound (k : RareWeakPDETest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖k.value x‖ ≤ C := by
  obtain ⟨C,hC⟩ := k.compact.exists_bound_of_continuousOn k.smooth.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport k.value
  · exact (hC x hx).trans (le_max_left _ _)
  · have h₀ : k.value x = 0 := by
      by_contra ht
      exact hx (subset_tsupport _ ht)
    rw [h₀,norm_zero]
    exact le_max_right _ _

theorem integrable_mul_rareWeakPDETest (k : RareWeakPDETest)
    {g : Coordinates 4 → ℝ} (hg : Integrable g) : Integrable (fun x => g x*k.value x) := by
  obtain ⟨C,_,hC⟩ := exists_rareWeakPDETest_bound k
  refine (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul
    k.smooth.continuous.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem tendsto_rareWeakPDETest_mul_L1_add_L2 (k : RareWeakPDETest)
    (F : ℕ → EuclideanRealL2) (F₀ : EuclideanRealL2) (hF : Tendsto F atTop (𝓝 F₀))
    (G : ℕ → Coordinates 4 → ℝ) (G₀ : Coordinates 4 → ℝ)
    (hG : ∀ n, Integrable (G n)) (hG₀ : Integrable G₀)
    (hGl : Tendsto (fun n => ∫ x,‖G n x-G₀ x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x,‖((F n x+G n x)-(F₀ x+G₀ x))*k.value x‖) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := exists_rareWeakPDETest_bound k
  have hK : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hL2 := tendsto_L1Norm_mul_fixedTest_L2 F F₀ hF k.value hK
  have hSum := hL2.add (hGl.const_mul C)
  simp only [mul_zero,add_zero] at hSum
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hSum
  refine .of_forall fun n => ?_
  let f (x : Coordinates 4) := (F n x-F₀ x)*k.value x
  let g (x : Coordinates 4) := (G n x-G₀ x)*k.value x
  have hf : Integrable f := by
    exact ((Lp.memLp (F n)).sub (Lp.memLp F₀)).integrable_mul hK
  have hg : Integrable g := integrable_mul_rareWeakPDETest k ((hG n).sub hG₀)
  have hEq (x : Coordinates 4) : ((F n x+G n x)-(F₀ x+G₀ x))*k.value x = f x+g x := by
    dsimp only [f,g]
    ring
  simp only [hEq]
  have hTri := integral_mono_ae (hf.add hg).norm (hf.norm.add hg.norm)
    (.of_forall fun x => norm_add_le (f x) (g x))
  simp only [Pi.add_apply] at hTri
  rw [integral_add hf.norm hg.norm] at hTri
  refine hTri.trans (add_le_add_left ?_ _)
  rw [← integral_const_mul]
  exact integral_mono_ae hg.norm (((hG n).sub hG₀).norm.const_mul C)
    (.of_forall fun x => by
      change ‖(G n x-G₀ x)*k.value x‖ ≤ C*‖G n x-G₀ x‖
      rw [norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

theorem rareKato_weak_of_smooth_approximation
    (u : EuclideanRealL2) (v : ℕ → Coordinates 4 → ℝ)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hv₂ : ∀ n, MemLp (v n) 2 volume)
    (hV : Tendsto (fun n => (hv₂ n).toLp (v n)) atTop (𝓝 u))
    (hVae : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (F₂ : ℕ → EuclideanRealL2) (F : EuclideanRealL2) (hF₂ : Tendsto F₂ atTop (𝓝 F))
    (F₁ : ℕ → Coordinates 4 → ℝ) (hF₁ : ∀ n, Integrable (F₁ n))
    (h B : Coordinates 4 → ℝ) (hh : MemLp h 2 volume) {μ : ℝ} (hμ : 0 ≤ μ)
    (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x))
    (hF₁l : Tendsto (fun n => ∫ x,‖F₁ n x-(h x*u x-μ*B x*u x)‖) atTop (𝓝 0))
    (hEq : ∀ n, rareStrongNegLaplacian (v n) =ᵐ[(volume : Measure (Coordinates 4))]
      fun x => F₂ n x+F₁ n x) :
    ∀ k : RareWeakPDETest, (∀ x, 0 ≤ k.value x) →
      (∫ x,|u x| * k.negativeLaplacian x) ≤ ∫ x,(|F x|+|h x| * |u x|)*k.value x := by
  intro k hk
  let G (x : Coordinates 4) := h x*u x-μ*B x*u x
  have hHu : Integrable (fun x => h x*u x) := hh.integrable_mul (Lp.memLp u)
  have hG : Integrable G := by simpa only [G,mul_assoc] using hHu.sub (hBu.const_mul μ)
  have hK : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hD : MemLp k.negativeLaplacian 2 volume := k.continuous_negativeLaplacian.memLp_of_hasCompactSupport
    k.hasCompactSupport_negativeLaplacian
  have hLeft : Integrable (fun x => |u x| * ‖k.negativeLaplacian x‖) := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp u).norm.integrable_mul hD.norm
  have hSource : Integrable (fun x => (F x+G x)*k.value x) := by
    simpa only [Pi.add_apply,add_mul] using ((Lp.memLp F).integrable_mul hK).add
      (integrable_mul_rareWeakPDETest k hG)
  have hRight : Integrable (fun x => (|F x|+|h x| * |u x|)*k.value x) := by
    simpa only [Pi.add_apply,add_mul,Real.norm_eq_abs,abs_mul] using
      ((Lp.memLp F).norm.integrable_mul hK).add (integrable_mul_rareWeakPDETest k hHu.norm)
  refine rareKato_test_limit k hk u F h B (Lp.memLp u).aestronglyMeasurable hμ hB hLeft ?_ hRight ?_
  · simpa only [G,← add_sub_assoc] using hSource
  · intro a ha
    let g := rareKatoSign a
    let S (n : ℕ) (x : Coordinates 4) := (F₂ n x+F₁ n x)*k.value x
    let S₀ (x : Coordinates 4) := (F x+G x)*k.value x
    have hS (n : ℕ) : Integrable (S n) := by
      simpa only [S,add_mul,Pi.add_apply] using ((Lp.memLp (F₂ n)).integrable_mul hK).add
        (integrable_mul_rareWeakPDETest k (hF₁ n))
    have hSc : Continuous g := continuous_iff_continuousAt.2 fun t => (hasDerivAt_rareKatoSign ha t).continuousAt
    have hSb (t : ℝ) : ‖g t‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_rareKatoSign_le_one ha t
    have hSl : Tendsto (fun n => ∫ x,‖S n x-S₀ x‖) atTop (𝓝 0) := by
      simpa only [S,S₀,sub_mul] using tendsto_rareWeakPDETest_mul_L1_add_L2 k F₂ F hF₂ F₁ G hF₁ hG hF₁l
    have hRt := tendsto_integral_L1_mul_bounded_test_of_ae S S₀ hS hSource hSl v u
      (fun n => (hv n).continuous.aestronglyMeasurable) hVae hSc zero_le_one hSb
    have hLt : Tendsto (fun n => ∫ x,rareKatoPhi a (v n x)*k.negativeLaplacian x) atTop
        (𝓝 (∫ x,rareKatoPhi a (u x)*k.negativeLaplacian x)) := by
      refine (tendsto_integral_fixedTest_mul_L2_nonlinear _ _ hV _ hD (rareKatoPhi_lipschitz ha)
        (rareKatoPhi_zero ha.le)).congr' (.of_forall fun n => ?_)
      apply integral_congr_ae
      filter_upwards [(hv₂ n).coeFn_toLp] with x hx
      rw [hx]
    have hOrder (n : ℕ) : (∫ x,rareKatoPhi a (v n x)*k.negativeLaplacian x) ≤
        ∫ x,S n x*g (v n x) := by
      change (∫ x,(rareKatoPhi a ∘ v n) x*k.negativeLaplacian x) ≤ _
      rw [integral_rareStrongNegLaplacian_mul_test_eq ((rareKatoPhi_contDiff ha).comp (hv n)) k]
      have hStrong : Continuous (rareStrongNegLaplacian (rareKatoPhi a ∘ v n)) :=
        (continuous_finset_sum _ fun i _ =>
          (rareDirectionalDerivative_contDiff
            (rareDirectionalDerivative_contDiff ((rareKatoPhi_contDiff ha).comp (hv n)) _) _).continuous).neg
      have hIntL : Integrable (fun x => rareStrongNegLaplacian (rareKatoPhi a ∘ v n) x*k.value x) :=
        (hStrong.mul k.smooth.continuous).integrable_of_hasCompactSupport
          (by simpa only [mul_comm] using k.compact.mul_right (f' := rareStrongNegLaplacian (rareKatoPhi a ∘ v n)))
      have hIntR : Integrable (fun x => S n x*g (v n x)) := by
        refine (hS n).norm.mono' ((hS n).aestronglyMeasurable.mul
          (hSc.comp (hv n).continuous).aestronglyMeasurable) (.of_forall fun x => ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hSb _) (norm_nonneg _)).trans_eq (mul_one _)
      refine integral_mono_ae hIntL hIntR ?_
      filter_upwards [hEq n] with x hx
      have h' := mul_le_mul_of_nonneg_right (rareStrongNegLaplacian_kato_le ha (hv n) x) (hk x)
      refine h'.trans_eq ?_
      change (g (v n x)*rareStrongNegLaplacian (v n) x)*k.value x = S n x*g (v n x)
      rw [hx]
      dsimp only [S]
      ring
    have h' := le_of_tendsto_of_tendsto hLt hRt (.of_forall hOrder)
    simpa only [S₀,G,g,← add_sub_assoc,mul_comm _ (rareKatoSign a _)] using h'

end FixedMass

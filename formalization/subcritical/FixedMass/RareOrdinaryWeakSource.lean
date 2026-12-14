import FixedMass.RareRayleighMarkedForm
import FixedMass.RareWeakGradientClosure
import FixedMass.RareLocalPairing
import FixedMass.RareUnscreenedWeakUniqueness

/-! The unscreened rare inverse equation and its form bound extend
from compact smooth sources to every Euclidean L² source. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

private theorem memLp_rareProfile_mul_smooth_test (h : EuclideanRealL2) (k : RareWeakPDETest) :
    MemLp (fun x ↦ h x*k.value x) 2 volume := by
  obtain ⟨B,hB,hTest⟩ := exists_rareSmoothTest_bound k
  apply ((Lp.memLp h).norm.const_mul B).mono'
    ((Lp.memLp h).aestronglyMeasurable.mul k.smooth.continuous.aestronglyMeasurable)
  filter_upwards with x
  change ‖h x*k.value x‖ ≤ B*‖h x‖
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hTest x) (norm_nonneg _)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 1300000 in
theorem rareOrdinary_weak_tests_of_all_sources
    (R L : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (h : EuclideanRealL2)
    (hEq : ∀ f k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ + ⟪k.asLp,L (R f.asLp)⟫_ℝ -
        (∫ x,h x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ) :
    ∀ f : EuclideanRealL2, ∀ k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,R f⟫_ℝ + ⟪k.asLp,L (R f)⟫_ℝ -
        (∫ x,h x*k.value x*R f x) = ⟪k.asLp,f⟫_ℝ := by
  intro f k
  let w := (memLp_rareProfile_mul_smooth_test h k).toLp (fun x ↦ h x*k.value x)
  have hw (g : EuclideanRealL2) : (∫ x,h x*k.value x*g x) = ⟪w,g⟫_ℝ := by
    simpa only [mul_comm (g _)] using rareL2_test_pairing g (memLp_rareProfile_mul_smooth_test h k)
  let S : Set EuclideanRealL2 := {u | ⟪k.negativeLaplacianAsLp,R u⟫_ℝ+⟪k.asLp,L (R u)⟫_ℝ-
    ⟪w,R u⟫_ℝ = ⟪k.asLp,u⟫_ℝ}
  have hClosed : IsClosed S := isClosed_eq
    (((continuous_const.inner R.continuous).add (continuous_const.inner (L.continuous.comp R.continuous))).sub
      (continuous_const.inner R.continuous)) (continuous_const.inner continuous_id)
  have hS : range RareWeakPDETest.asLp ⊆ S := by
    rintro u ⟨a,rfl⟩
    change ⟪k.negativeLaplacianAsLp,R a.asLp⟫_ℝ + ⟪k.asLp,L (R a.asLp)⟫_ℝ -
      ⟪w,R a.asLp⟫_ℝ = ⟪k.asLp,a.asLp⟫_ℝ
    rw [← hw]
    exact hEq a k
  rw [hw]
  exact closure_minimal hS hClosed (denseRange_rareWeakPDETest_asLp f)

set_option maxHeartbeats 1300000 in
theorem rareOrdinary_form_domain_of_all_sources
    (hTalenti : TalentiSharpSobolev4) (R L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : EuclideanRealL2) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq)
    (hL : ∀ u, 0 ≤ ⟪u,L u⟫_ℝ)
    (hRate : ∀ f : RareWeakPDETest, ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t (R f.asLp)-R f.asLp‖ ≤ C*t^β)
    (hEq : ∀ f k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ + ⟪k.asLp,L (R f.asLp)⟫_ℝ -
        (∫ x,h x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ) :
    ∀ f : EuclideanRealL2, MemLp (⇑(R f)) 4 volume := by
  have hSmooth (f : RareWeakPDETest) : ∃ du : Fin 4 → EuclideanRealL2,
      hasWeakGradient4 (R f.asLp) (fun i ↦ du i) ∧ gradientEnergy4 (fun i ↦ du i) ≤ ⟪R f.asLp,f.asLp⟫_ℝ/κ := by
    obtain ⟨A,β,hA,hβ,hHeat⟩ := hRate f
    let u := R f.asLp
    let Z : ℕ → Coordinates 4 → ℝ := 0
    have hZ : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ Z n x := fun _ ↦ .of_forall fun _ ↦ le_rfl
    have hI : ∀ n, Integrable (fun x ↦ Z n x*u x) := by simp [Z]
    have hSum : Summable (fun n ↦ ∫ x, ‖Z n x*u x‖) := by
      simpa only [Z,Pi.zero_apply,zero_mul,norm_zero,integral_zero] using
        (summable_zero : Summable (fun _ : ℕ ↦ (0:ℝ)))
    have hEq' (k : RareWeakPDETest) : ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,L u⟫_ℝ -
          (∫ x,h x*k.value x*u x) + (∑' i, (1:ℝ)*(∫ x,k.value x*Z i x*u x)) = ⟪k.asLp,f.asLp⟫_ℝ := by
      simpa only [Z,Pi.zero_apply,mul_zero,zero_mul,integral_zero,tsum_zero,add_zero] using hEq f k
    obtain ⟨du,hGrad,_,hEnergy⟩ := rare_marked_form_energy_of_limit_tests hTalenti u f.asLp L hA hβ hHeat
      h (Lp.memLp h) Z zero_lt_one hZ hI hSum hEq'
    have hCo : (∫ x,(L u) x*u x) = ⟪u,L u⟫_ℝ := by rw [L2.inner_def]; rfl
    have hSrc : (∫ x,f.asLp x*u x) = ⟪u,f.asLp⟫_ℝ := by rw [L2.inner_def]; rfl
    simp only [Z,rareSummedAddedPotential,Pi.zero_apply,tsum_zero,zero_mul,integral_zero,mul_zero,add_zero,
      hCo,hSrc] at hEnergy
    obtain ⟨hu₄,hSob⟩ := hTalenti u (fun i ↦ du i) (Lp.memLp u) (fun i ↦ Lp.memLp (du i)) hGrad
    have hCoerce := (profile_form_coercivity hκ₁ (Real.sqrt_nonneg _) (hL u) hSmall
      (potential_pairing_abs_le (Lp.memLp h) hu₄) hSob).1
    refine ⟨du,hGrad,(le_div_iff₀ hκ).2 ?_⟩
    rw [mul_comm]
    linarith only [hCoerce,hEnergy,hL u]
  intro f
  have hs : ∀ n : ℕ, ∃ k : RareWeakPDETest, dist k.asLp f < 1/((n:ℝ)+1) := by
    intro n
    obtain ⟨g,hg,hc,h⟩ := exists_rareSmooth_compact_approximation_l2 f (show 0 < 1/((n:ℝ)+1) by positivity)
    refine ⟨⟨g,hg,hc⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact h
  choose k hk using hs
  have hK : Tendsto (fun n ↦ (k n).asLp) atTop (𝓝 f) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
      (.of_forall fun n ↦ (hk n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hR := R.continuous.continuousAt.tendsto.comp hK
  choose du hdu hE using fun n ↦ hSmooth (k n)
  have hBound : Tendsto (fun n ↦ ⟪R (k n).asLp,(k n).asLp⟫_ℝ/κ) atTop (𝓝 (⟪R f,f⟫_ℝ/κ)) :=
    (hR.inner hK).div_const κ
  obtain ⟨D,hGrad,_⟩ := hasWeakGradient4_of_L2_limit_energy_bound
    (fun n ↦ R (k n).asLp) (R f) hR du hdu _ _ hBound
    (.of_forall fun n ↦ by simpa only [gradientEnergy4,rareL2_integral_sq] using hE n)
  exact (hTalenti (R f) (fun i ↦ D i) (Lp.memLp (R f)) (fun i ↦ Lp.memLp (D i)) hGrad).1

set_option maxHeartbeats 1300000 in
theorem rareOrdinary_resolvent_identity_of_weak_probes
    (hTalenti : TalentiSharpSobolev4) (R L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : EuclideanRealL2) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq)
    (hL : ∀ u, 0 ≤ ⟪u,L u⟫_ℝ)
    (hEq : ∀ f : EuclideanRealL2, ∀ k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,R f⟫_ℝ + ⟪k.asLp,L (R f)⟫_ℝ -
        (∫ x,h x*k.value x*R f x) = ⟪k.asLp,f⟫_ℝ)
    (hL4 : ∀ f : EuclideanRealL2, MemLp (⇑(R f)) 4 volume)
    (p g f : EuclideanRealL2) (hg : MemLp (⇑g) 4 volume)
    (hP : ∀ k : RareWeakPDETest,
      ⟪k.asLp,p⟫_ℝ = ⟪k.negativeLaplacianAsLp,g⟫_ℝ + ⟪k.asLp,L g⟫_ℝ)
    (hF : ⇑f =ᵐ[volume] fun x ↦ h x*g x) :
    R p = g+R f := by
  let u := R p-g-R f
  let Z : ℕ → Coordinates 4 → ℝ := 0
  have hI : ∀ n, Integrable (fun x ↦ Z n x*u x) := by simp [Z]
  have hSum : Summable (fun n ↦ ∫ x, ‖Z n x*u x‖) := by
    simpa only [Z,Pi.zero_apply,zero_mul,norm_zero,integral_zero] using
      (summable_zero : Summable (fun _ : ℕ ↦ (0:ℝ)))
  have hWeak (k : RareWeakPDETest) :
      ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,L u⟫_ℝ -
        (∫ x,h x*k.value x*u x) + (∑' i, (1:ℝ)*(∫ x,k.value x*Z i x*u x)) =
          ⟪k.asLp,(0:EuclideanRealL2)⟫_ℝ := by
    let w := (memLp_rareProfile_mul_smooth_test h k).toLp (fun x ↦ h x*k.value x)
    have hW (v : EuclideanRealL2) : (∫ x,h x*k.value x*v x) = ⟪w,v⟫_ℝ := by
      rw [← rareL2_test_pairing v (memLp_rareProfile_mul_smooth_test h k)]
      exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    have hSrc : ⟪k.asLp,f⟫_ℝ = ⟪w,g⟫_ℝ := by
      have hTest : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
      change ⟪hTest.toLp k.value,f⟫_ℝ = _
      rw [← rareL2_test_pairing f hTest,← hW]
      apply integral_congr_ae
      filter_upwards [hF] with z hz
      change f z*k.value z = h z*k.value z*g z
      rw [hz]
      ring
    have hp := hEq p k
    have hf := hEq f k
    rw [hW] at hp hf
    rw [hW]
    simp only [u,map_sub,inner_sub_right,Z,Pi.zero_apply,mul_zero,zero_mul,integral_zero,tsum_zero,
      add_zero,inner_zero_right]
    linarith only [hp,hf,hP k,hSrc]
  have hWeak' := hasWeakNegativeLaplacian4_of_marked_limit_tests u 0 L h (Lp.memLp h) Z 1 hI hSum hWeak
  have hEq₀ : hasWeakNegativeLaplacian4 u (fun x ↦ -(L u) x+h x*u x) := by
    intro k
    rw [hWeak' k]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with x hx
    rw [hx]
    simp [Z,rareSummedAddedPotential]
  have hU₄ : MemLp (⇑u) 4 volume := by
    have h1 : MemLp (⇑(R p-g)) 4 volume := ((hL4 p).sub hg).ae_eq
      (Lp.coeFn_sub (R p) g).symm
    exact (h1.sub (hL4 f)).ae_eq (Lp.coeFn_sub (R p-g) (R f)).symm
  have hL₀ : 0 ≤ ∫ x,(L u) x*u x := by
    have hEq : (∫ x,(L u) x*u x) = ⟪u,L u⟫_ℝ := by rw [L2.inner_def]; rfl
    rw [hEq]
    exact hL u
  have hZero := rare_unscreened_homogeneous_weak_solution_eq_zero hTalenti u hU₄ L hL₀
    h (Lp.memLp h) hκ hκ₁ hSmall hEq₀
  exact sub_eq_zero.mp (by simpa only [u,sub_sub] using hZero)

end FixedMass

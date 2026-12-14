import FixedMass.RareMarkedFormEnergy
import FixedMass.RareBaselineFreeForm
import FixedMass.RareRayleighHighZoom
import FixedMass.RareSmoothApproximation

/-! The tested marked weak equation supplies both form comparisons in
the high-zoom contradiction on every L² source. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 850000

theorem denseRange_rareWeakPDETest_asLp : DenseRange RareWeakPDETest.asLp := by
  intro u
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨g,hg,hc,h⟩ := exists_rareSmooth_compact_approximation_l2 u hε
  refine ⟨(⟨g,hg,hc⟩ : RareWeakPDETest).asLp,mem_range_self _,?_⟩
  rw [dist_eq_norm]
  exact h

private theorem rare_form_bound_of_compact_sources (R L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : ∀ f : RareWeakPDETest, ⟪R f.asLp,L (R f.asLp)⟫_ℝ ≤ ⟪R f.asLp,f.asLp⟫_ℝ) :
    ∀ f, ⟪R f,L (R f)⟫_ℝ ≤ ⟪R f,f⟫_ℝ := by
  let S := {f : EuclideanRealL2 | ⟪R f,L (R f)⟫_ℝ ≤ ⟪R f,f⟫_ℝ}
  have hS : IsClosed S := isClosed_le (R.continuous.inner (L.continuous.comp R.continuous))
    (R.continuous.inner continuous_id)
  have hSubset : range RareWeakPDETest.asLp ⊆ S := by rintro x ⟨f,rfl⟩; exact h f
  exact fun f => closure_minimal hSubset hS (denseRange_rareWeakPDETest_asLp f)

namespace RareRayleighScales

theorem highZoom_form_bounds_of_marked_limit_equations (d : RareRayleighScales)
    (hTalenti : TalentiSharpSobolev4) {κ μ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hμ : 0 < μ)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq)
    (R : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (B : ℕ → ℕ → Coordinates 4 → ℝ)
    (hB₀ : ∀ j i, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B j i x)
    (hB : ∀ j (f : RareWeakPDETest) i, Integrable (fun x => B j i x*R j f.asLp x))
    (hSum : ∀ j (f : RareWeakPDETest), Summable (fun i => ∫ x,‖B j i x*R j f.asLp x‖))
    (hRate : ∀ j (f : RareWeakPDETest), ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t (R j f.asLp)-R j f.asLp‖ ≤ C*t^β)
    (hEq : ∀ j (f k : RareWeakPDETest),
      ⟪k.negativeLaplacianAsLp,R j f.asLp⟫_ℝ + ⟪k.asLp,d.correction j (R j f.asLp)⟫_ℝ -
        (∫ x,h x*k.value x*R j f.asLp x) + (∑' i, μ*(∫ x,k.value x*B j i x*R j f.asLp x)) = ⟪k.asLp,f.asLp⟫_ℝ) :
    (∀ f, ⟪R 0 f,(d.correction 0-rareEuclideanCorrection zero_lt_one+
      κ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2)) (R 0 f)⟫_ℝ ≤ ⟪R 0 f,f⟫_ℝ) ∧
      ∀ j f, ⟪R j f,d.correction j (R j f)⟫_ℝ ≤ ⟪R j f,f⟫_ℝ := by
  have hLow (j : ℕ) (f : RareWeakPDETest) :
      ∃ du : Fin 4 → EuclideanRealL2, hasWeakGradient4 (R j f.asLp) (fun i => du i) ∧
        κ*gradientEnergy4 (fun i => du i)+⟪R j f.asLp,d.correction j (R j f.asLp)⟫_ℝ ≤ ⟪R j f.asLp,f.asLp⟫_ℝ := by
    let u := R j f.asLp
    obtain ⟨C,β,hC,hβ,hHeat⟩ := hRate j f
    obtain ⟨du,hWeak,hBU₂,hEnergy⟩ := rare_marked_form_energy_of_limit_tests hTalenti u f.asLp
      (d.correction j) hC hβ hHeat h hh (B j) hμ (hB₀ j) (hB j f) (hSum j f) (hEq j f)
    have hMarked : 0 ≤ μ*(∫ x,rareSummedAddedPotential (B j) x*(u x)^2) := by
      apply mul_nonneg hμ.le
      apply integral_nonneg_of_ae
      filter_upwards [ae_all_iff.2 (hB₀ j)] with x hx
      exact mul_nonneg (tsum_nonneg hx) (sq_nonneg _)
    have hCoerce : (∫ x,(d.correction j u) x*u x) = ⟪u,d.correction j u⟫_ℝ := by
      rw [L2.inner_def]
      rfl
    have hF : (∫ x,f.asLp x*u x) = ⟪u,f.asLp⟫_ℝ := by
      rw [L2.inner_def]
      rfl
    rw [hCoerce,hF] at hEnergy
    obtain ⟨hu₄,hSob⟩ := hTalenti u (fun i => du i) (Lp.memLp u) (fun i => Lp.memLp (du i)) hWeak
    have hPos : 0 ≤ ⟪u,d.correction j u⟫_ℝ := rareEuclideanCorrection_form_nonneg (sq_pos_of_pos (d.hη₀ j)) u
    have hLower := (profile_form_coercivity hκ₁ (Real.sqrt_nonneg _) hPos hSmall
      (potential_pairing_abs_le hh hu₄) hSob).1
    exact ⟨du,hWeak,hLower.trans (by linarith only [hEnergy,hMarked])⟩
  constructor
  · apply rare_form_bound_of_compact_sources
    intro f
    obtain ⟨du,hWeak,hE⟩ := hLow 0 f
    let u := R 0 f.asLp
    let L₁ := rareEuclideanCorrection zero_lt_one
    have hD : κ*‖u‖^2 ≤ κ*(gradientEnergy4 (fun i => du i)+⟪u,L₁ u⟫_ℝ) :=
      mul_le_mul_of_nonneg_left (rare_baseline_free_form_lower u du hWeak) hκ.le
    have hL₁ : 0 ≤ (1-κ)*⟪u,L₁ u⟫_ℝ :=
      mul_nonneg (sub_nonneg.mpr hκ₁) (rareEuclideanCorrection_form_nonneg zero_lt_one u)
    change ⟪u,(d.correction 0-L₁+κ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2)) u⟫_ℝ ≤ ⟪u,f.asLp⟫_ℝ
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_add_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    change κ*gradientEnergy4 (fun i => du i)+⟪u,d.correction 0 u⟫_ℝ ≤ ⟪u,f.asLp⟫_ℝ at hE
    linarith only [hE,hD,hL₁]
  · intro j
    apply rare_form_bound_of_compact_sources
    intro f
    obtain ⟨du,_,hE⟩ := hLow j f
    have hG : 0 ≤ gradientEnergy4 (fun i => du i) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_left (mul_nonneg hκ.le hG)).trans hE

end RareRayleighScales
end FixedMass

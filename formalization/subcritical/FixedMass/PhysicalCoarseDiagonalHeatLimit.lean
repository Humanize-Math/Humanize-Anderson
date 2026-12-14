import FixedMass.PhysicalCoarsePeriodicHeatProfile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! The squared norm of the full diagonal sum of heat tensor tests
converges on growing tori, retaining all mixed terms. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem integrable_coarseGaussian_sup_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Coordinates 4 ↦ Real.exp (-(a*‖x‖^2))) := by
  have h := Integrable.fintype_prod (f := fun _ : Fin 4 ↦ fun x : ℝ ↦ Real.exp (-(a/4)*x^2))
    (fun _ ↦ by simpa only [neg_mul] using integrable_exp_neg_mul_sq (show 0 < a/4 by positivity))
  apply h.mono' (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)).neg).aestronglyMeasurable
  refine .of_forall fun x ↦ ?_
  change ‖Real.exp (-(a*‖x‖^2))‖ ≤ ∏ i : Fin 4, Real.exp (-(a/4)*(x i)^2)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hSq : (∑ i, (x i)^2) ≤ 4 * ‖x‖^2 := by
    calc
      _ ≤ ∑ _i : Fin 4, ‖x‖^2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs (x j),← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) _
      _ = _ := by simp
  nlinarith only [mul_le_mul_of_nonneg_left hSq ha.le]

set_option maxHeartbeats 1300000 in
theorem tendsto_coarsePeriodic_heatTensor_diagonal_sq_integral
    {ι I : Type*} {l : Filter ι} [l.IsCountablyGenerated] [Fintype I]
    (L : ι → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (s u : I → ι → ℝ) (s₀ u₀ : I → ℝ) (hs₀ : ∀ j, 0 < s₀ j) (hu₀ : ∀ j, 0 < u₀ j)
    (hs : ∀ j, Tendsto (s j) l (𝓝 (s₀ j))) (hu : ∀ j, Tendsto (u j) l (𝓝 (u₀ j)))
    {τ T R : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (hWindow : ∀ᶠ i in l, ∀ j, s j i ∈ Icc τ T ∧ u j i ∈ Icc τ T)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (hSuppF : ∀ j y, R < ‖y‖ → f j y = 0) (hSuppK : ∀ j y, R < ‖y‖ → k j y = 0) :
    Tendsto (fun i ↦ letI : Fact (0 < L i) := ⟨hL₀ i⟩;
      ∫ p : PAMTorus (L i), (∑ j, a j * coarsePeriodicHeatProfile (L i) (s j i) (f j) p *
        coarsePeriodicHeatProfile (L i) (u j i) (k j) p)^2) l
      (𝓝 (∫ x, (∑ j, a j * coarseEuclideanHeatProfile (s₀ j) (f j) x *
        coarseEuclideanHeatProfile (u₀ j) (k j) x)^2)) := by
  obtain ⟨B,hB,hGauss⟩ := exists_coarsePeriodicHeatProfile_gaussian_bound_on_window hτ hT hR
  let F (i : ι) (p : PAMTorus (L i)) : ℝ :=
    letI : Fact (0 < L i) := ⟨hL₀ i⟩
    ∑ j, a j * coarsePeriodicHeatProfile (L i) (s j i) (f j) p *
      coarsePeriodicHeatProfile (L i) (u j i) (k j) p
  let G (x : Coordinates 4) := ∑ j, a j * coarseEuclideanHeatProfile (s₀ j) (f j) x *
    coarseEuclideanHeatProfile (u₀ j) (k j) x
  let C := ∑ j, |a j| * (B * (∫ y, ‖f j y‖)) * (B * (∫ y, ‖k j y‖))
  let W (x : Coordinates 4) := C * Real.exp (-(‖x‖^2/(8*T)))
  have hWI : Integrable (fun x ↦ (W x)^2) := by
    have h := (integrable_coarseGaussian_sup_norm (show 0 < 1/(4*T) by positivity)).const_mul (C^2)
    refine h.congr (.of_forall fun x ↦ ?_)
    simp only [W,mul_pow,← Real.exp_nat_mul]
    congr 2
    ring
  refine tendsto_coarsePeriodic_diagonal_sq_integral L hL₀ hL F G W ?_ ?_ hWI ?_
  · intro i
    letI : Fact (0 < L i) := ⟨hL₀ i⟩
    exact Finset.measurable_sum _ fun j _ ↦ ((measurable_coarsePeriodicHeatProfile (L i) (s j i) (f j) (hf j)).const_mul _).mul
      (measurable_coarsePeriodicHeatProfile (L i) (u j i) (k j) (hk j))
  · filter_upwards [hL.eventually_ge_atTop (2*Real.sqrt T),hWindow] with i hLi hTi
    intro x hx
    letI : Fact (0 < L i) := ⟨hL₀ i⟩
    let p := torusProjection4 (L i) x
    let E := Real.exp (-(‖x‖^2/(16*T)))
    have hE : 0 ≤ E := Real.exp_nonneg _
    change ‖F i p‖ ≤ W x
    dsimp only [F]
    refine (norm_sum_le _ _).trans ?_
    have hPow : E*E = Real.exp (-(‖x‖^2/(8*T))) := by dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
    dsimp only [W,C]
    rw [← hPow,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul,norm_mul,Real.norm_eq_abs]
    have h₁ := hGauss hLi (hTi j).1 (f j) (hf j) (hfi j) (hSuppF j) x hx
    have h₂ := hGauss hLi (hTi j).2 (k j) (hk j) (hki j) (hSuppK j) x hx
    have h₀ : 0 ≤ B * (∫ y, ‖f j y‖) * E := mul_nonneg (mul_nonneg hB (integral_nonneg (fun _ ↦ norm_nonneg _))) hE
    change |coarsePeriodicHeatProfile (L i) (s j i) (f j) p| ≤ B * (∫ y, ‖f j y‖) * E at h₁
    change |coarsePeriodicHeatProfile (L i) (u j i) (k j) p| ≤ B * (∫ y, ‖k j y‖) * E at h₂
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) h₂ (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) h₀)).trans_eq (by ring)
  · refine .of_forall fun x ↦ tendsto_finset_sum _ (fun j _ ↦ ?_)
    have h₁ := tendsto_coarsePeriodicHeatProfile_projection L (s j) hL₀ hL (hs₀ j) (hs j) (f j) (hf j) (hfi j) x
    have h₂ := tendsto_coarsePeriodicHeatProfile_projection L (u j) hL₀ hL (hu₀ j) (hu j) (k j) (hk j) (hki j) x
    exact (h₁.const_mul (a j)).mul h₂

end FixedMass

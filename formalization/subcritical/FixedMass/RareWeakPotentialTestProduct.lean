import FixedMass.RareWeakLimitTesting

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
theorem tendsto_rare_weakPotential_test_product
    (h u : EuclideanRealL2) (f : ℕ → Coordinates 4 → ℝ) (g : Coordinates 4 → ℝ)
    (hMeas : ∀ n, Measurable (f n)) (hg : Measurable g)
    {A : ℝ} (hA : 0 ≤ A) (hgA : ∀ x, ‖g x‖ ≤ A)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hUnif : ∀ n x, ‖f n x-g x‖ ≤ ε n)
    (v : ℕ → EuclideanRealL2) (hV : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n ↦ ∫ x,h x*(f n x*v n x)) atTop (𝓝 (∫ x,h x*(g x*u x))) := by
  let c (n : ℕ) := A+ε n
  have hc (n : ℕ) : 0 ≤ c n := add_nonneg hA (hε n)
  have hcB (n : ℕ) (x : Coordinates 4) : ‖f n x‖ ≤ c n := by
    calc
      _ = ‖(f n x-g x)+g x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f n x-g x‖+‖g x‖ := norm_add_le _ _
      _ ≤ _ := by dsimp only [c]; linarith only [hUnif n x,hgA x]
  have hLpG : MemLp (fun x ↦ g x*h x) 2 volume := by
    refine ((Lp.memLp h).norm.const_mul A).mono' (hg.mul (Lp.stronglyMeasurable h).measurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hgA x) (norm_nonneg _)
  have hLpF (n : ℕ) : MemLp (fun x ↦ f n x*h x) 2 volume := by
    refine ((Lp.memLp h).norm.const_mul (c n)).mono' ((hMeas n).mul (Lp.stronglyMeasurable h).measurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcB n x) (norm_nonneg _)
  let a := hLpG.toLp _
  let b (n : ℕ) := (hLpF n).toLp _
  have ha : ⇑a =ᵐ[volume] fun x ↦ g x*h x := hLpG.coeFn_toLp
  have hb (n : ℕ) : ⇑(b n) =ᵐ[volume] fun x ↦ f n x*h x := (hLpF n).coeFn_toLp
  have hNorm (n : ℕ) : ‖b n-a‖ ≤ ε n * ‖h‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (b n) a,hb n,ha] with x hx hBx hAx
    rw [hx,Pi.sub_apply,hBx,hAx,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hUnif n x) (norm_nonneg _)
  have hDiff : Tendsto (fun n ↦ ‖b n-a‖) atTop (𝓝 0) := by
    have hh := hε₀.mul_const ‖h‖
    rw [zero_mul] at hh
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hNorm hh
  have hB : Tendsto b atTop (𝓝 a) := tendsto_iff_norm_sub_tendsto_zero.mpr hDiff
  have hPair : Tendsto (fun n ↦ ⟪b n,v n⟫_ℝ) atTop (𝓝 ⟪a,u⟫_ℝ) := hB.inner hV
  have hFin (n : ℕ) : ⟪b n,v n⟫_ℝ = ∫ x,h x*(f n x*v n x) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb n] with x hx
    rw [hx]
    rw [RCLike.inner_apply',RCLike.conj_to_real]
    ring
  have hLim : ⟪a,u⟫_ℝ = ∫ x,h x*(g x*u x) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx]
    rw [RCLike.inner_apply',RCLike.conj_to_real]
    ring
  rw [hLim] at hPair
  exact hPair.congr hFin

end FixedMass

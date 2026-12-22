import FixedMass.RareBesselTestCutoff
import FixedMass.RareHeatGradientBound
import FixedMass.RareMorreyHeat

/-! Extend the exact weak equation with L² + L¹ source to bounded
noncompact tests. This uses the expanding cutoff argument of
FixedMass.RareBesselTestCutoff without the sign restriction. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3000

private theorem integrable_mul_bounded_right_rare {f g : Coordinates 4 → ℝ} (hf : Integrable f)
    (hg : AEStronglyMeasurable g volume) (M : ℝ) (hG : ∀ x, ‖g x‖ ≤ M) :
    Integrable (fun x => f x*g x) :=
  (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.mul hg)
    (.of_forall fun x => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hG x) (norm_nonneg _)))

private theorem tendsto_integral_mul_vanishing_cutoff {f : Coordinates 4 → ℝ} (hf : Integrable f)
    (w : ℕ → Coordinates 4 → ℝ) (hw : ∀ n, Continuous (w n)) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hBound : ∀ n x, ‖w n x‖ ≤ d n) :
    Tendsto (fun n => ∫ x,f x*w n x) atTop (𝓝 0) := by
  have hNorm (n : ℕ) : ‖∫ x,f x*w n x‖ ≤ (∫ x,‖f x‖)*d n := by
    rw [← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (integrable_mul_bounded_right_rare hf (hw n).aestronglyMeasurable _ (hBound n)).norm
        (hf.norm.mul_const _) (.of_forall fun x => ?_))
    change ‖f x*w n x‖ ≤ ‖f x‖*d n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound n x) (norm_nonneg _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall hNorm) ?_
  simpa only [mul_zero] using hd.const_mul (∫ x,‖f x‖)

theorem bounded_test
    {u F₂ F₁ : Coordinates 4 → ℝ}
    (hu : MemLp u 2 volume) (hF₂ : MemLp F₂ 2 volume) (hF₁ : Integrable F₁)
    (hWeak : hasWeakNegativeLaplacian4 u (fun x => F₂ x + F₁ x))
    {g : Coordinates 4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hG2 : MemLp g 2 volume) {M : ℝ} (hGB : ∀ x, ‖g x‖ ≤ M)
    (hG1 : ∀ i : Fin 4, MemLp (rareDirectionalDerivative (Pi.single i 1) g) 2 volume)
    (hGΔ : MemLp (rareStrongNegLaplacian g) 2 volume) :
    (∫ x,u x*rareStrongNegLaplacian g x) =
      (∫ x,F₂ x*g x)+(∫ x,F₁ x*g x) := by
  let ζ := rareExpandingCutoff
  let c := rareCutoffScale
  let e (i : Fin 4) : Coordinates 4 := Pi.single i 1
  let D (i : Fin 4) := rareDirectionalDerivative (e i)
  let k (n : ℕ) : RareWeakPDETest := ⟨fun x => g x*ζ n x,
    hg.mul (rareExpandingCutoff_contDiff n), (rareExpandingCutoff_compact n).mul_left⟩
  have hGb : Integrable (fun x => F₁ x*g x) := integrable_mul_bounded_right_rare hF₁
    hg.continuous.aestronglyMeasurable M hGB
  have hF0 : Tendsto (fun n => ∫ x,F₁ x*(k n).value x) atTop (𝓝 (∫ x,F₁ x*g x)) := by
    simpa only [k,ζ,mul_assoc] using tendsto_integral_mul_expandingCutoff (fun x => F₁ x*g x) hGb
  have hF2 : Tendsto (fun n => ∫ x,F₂ x*(k n).value x) atTop (𝓝 (∫ x,F₂ x*g x)) := by
    simpa only [k,ζ,mul_assoc] using
      tendsto_integral_mul_expandingCutoff (fun x => F₂ x*g x) (hF₂.integrable_mul hG2)
  have hUΔ : Tendsto (fun n => ∫ x,u x*rareStrongNegLaplacian g x*ζ n x) atTop
      (𝓝 (∫ x,u x*rareStrongNegLaplacian g x)) :=
    tendsto_integral_mul_expandingCutoff _ (hu.integrable_mul hGΔ)
  have hE (i : Fin 4) : Tendsto (fun n => ∫ x,u x*D i g x*D i (ζ n) x) atTop (𝓝 0) := by
    obtain ⟨C,hC,hCD⟩ := rareExpandingCutoff_directional_bound (e i)
    apply tendsto_integral_mul_vanishing_cutoff (hu.integrable_mul (hG1 i))
      (fun n => D i (ζ n)) (fun n => (rareDirectionalDerivative_contDiff (rareExpandingCutoff_contDiff n) _).continuous)
      (d := fun n => C*c n) _ hCD
    simpa only [mul_zero] using rareCutoffScale_tendsto.const_mul C
  have hE₂ (i : Fin 4) : Tendsto (fun n => ∫ x,u x*g x*D i (D i (ζ n)) x) atTop (𝓝 0) := by
    obtain ⟨C,hC,hCD⟩ := rareExpandingCutoff_directionalSecond_bound (e i)
    apply tendsto_integral_mul_vanishing_cutoff (hu.integrable_mul hG2)
      (fun n => D i (D i (ζ n))) (fun n => (rareDirectionalDerivative_contDiff
        (rareDirectionalDerivative_contDiff (rareExpandingCutoff_contDiff n) _) _).continuous)
      (d := fun n => C*(c n)^2) _ hCD
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using
      (rareCutoffScale_tendsto.pow 2).const_mul C
  have hTerms (n : ℕ) : (∫ x,u x*(k n).negativeLaplacian x) =
      (∫ x,u x*rareStrongNegLaplacian g x*ζ n x) -
        (∑ i : Fin 4,∫ x,u x*g x*D i (D i (ζ n)) x) -
        2*(∑ i : Fin 4,∫ x,u x*D i g x*D i (ζ n) x) := by
    have hPoint (x : Coordinates 4) : u x*(k n).negativeLaplacian x =
      u x*rareStrongNegLaplacian g x*ζ n x -
        (∑ i : Fin 4,u x*g x*D i (D i (ζ n)) x) -
        2*(∑ i : Fin 4,u x*D i g x*D i (ζ n) x) := by
      rw [← rareStrongNegLaplacian_eq_test (k n)]
      change u x*rareStrongNegLaplacian (fun x => g x*ζ n x) x = _
      rw [rareStrongNegLaplacian_product hg (rareExpandingCutoff_contDiff n)]
      change u x*(rareStrongNegLaplacian g x*ζ n x + g x*(-∑ i : Fin 4,D i (D i (ζ n)) x) -
        2*(∑ i : Fin 4,D i g x*D i (ζ n) x)) = _
      have hCross : (∑ i : Fin 4,u x*D i g x*D i (ζ n) x) =
          u x*(∑ i : Fin 4,D i g x*D i (ζ n) x) := by
        simp only [Finset.mul_sum,mul_assoc]
      rw [hCross]
      simp only [← Finset.mul_sum]
      ring
    have hInt0 : Integrable (fun x => u x*rareStrongNegLaplacian g x*ζ n x) :=
      integrable_mul_bounded_right_rare (hu.integrable_mul hGΔ)
        (rareExpandingCutoff_contDiff n).continuous.aestronglyMeasurable 1 (rareExpandingCutoff_abs_le n)
    have hInt1 (i : Fin 4) : Integrable (fun x => u x*g x*D i (D i (ζ n)) x) := by
      obtain ⟨C,_,hC⟩ := rareExpandingCutoff_directionalSecond_bound (e i)
      have hd : Continuous (D i (D i (ζ n))) :=
        (rareDirectionalDerivative_contDiff
          (rareDirectionalDerivative_contDiff (rareExpandingCutoff_contDiff n) (e i)) (e i)).continuous
      exact integrable_mul_bounded_right_rare (hu.integrable_mul hG2)
        hd.aestronglyMeasurable _ (hC n)
    have hInt2 (i : Fin 4) : Integrable (fun x => u x*D i g x*D i (ζ n) x) := by
      obtain ⟨C,_,hC⟩ := rareExpandingCutoff_directional_bound (e i)
      exact integrable_mul_bounded_right_rare (hu.integrable_mul (hG1 i))
        (rareDirectionalDerivative_contDiff (rareExpandingCutoff_contDiff n) _).continuous.aestronglyMeasurable _ (hC n)
    have hSum1 : Integrable (fun x => ∑ i : Fin 4,u x*g x*D i (D i (ζ n)) x) :=
      integrable_finset_sum _ (fun i _ => hInt1 i)
    have hSum2 : Integrable (fun x => ∑ i : Fin 4,u x*D i g x*D i (ζ n) x) :=
      integrable_finset_sum _ (fun i _ => hInt2 i)
    have hD₁ : Integrable (fun x => u x*rareStrongNegLaplacian g x*ζ n x -
        ∑ i : Fin 4,u x*g x*D i (D i (ζ n)) x) := hInt0.sub hSum1
    simp_rw [hPoint]
    rw [integral_sub hD₁ (hSum2.const_mul 2),integral_sub hInt0 hSum1,
      integral_const_mul,integral_finset_sum _ (fun i _ => hInt1 i),integral_finset_sum _ (fun i _ => hInt2 i)]
  have hSum := tendsto_finset_sum (s := Finset.univ) (fun i _ => hE i)
  have hSum₂ := tendsto_finset_sum (s := Finset.univ) (fun i _ => hE₂ i)
  have hLap : Tendsto (fun n => ∫ x,u x*(k n).negativeLaplacian x) atTop
      (𝓝 (∫ x,u x*rareStrongNegLaplacian g x)) := by
    simpa only [hTerms,Finset.sum_const_zero,mul_zero,sub_zero] using (hUΔ.sub hSum₂).sub (hSum.const_mul 2)
  refine tendsto_nhds_unique hLap ((hF2.add hF0).congr' (.of_forall fun n => ?_))
  dsimp only
  rw [hWeak (k n)]
  simp only [add_mul]
  have hkn := (k n).smooth.continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := volume) (k n).compact
  obtain ⟨C,hC⟩ := (k n).compact.exists_bound_of_continuous (k n).smooth.continuous
  exact (integral_add (hF₂.integrable_mul hkn)
    (integrable_mul_bounded_right_rare hF₁ (k n).smooth.continuous.aestronglyMeasurable C hC)).symm

end Critical.Shield.Alarm.Morrey


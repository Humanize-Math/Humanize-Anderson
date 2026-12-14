import FixedMass.RareBesselPowerTest

/-! The nonlinear energy identity for positive Bessel solutions.
It gives the required gain using Talenti's sharp Sobolev inequality. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem rare_shiftPower_gradient_energy
    (hSobolev : TalentiSharpSobolev4) {v F : Coordinates 4 → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv₀ : ∀ x, 0 ≤ v x) (hv₂ : MemLp v 2 volume)
    (hV1 : ∀ i : Fin 4, MemLp (rareDirectionalDerivative (Pi.single i 1) v) 2 volume)
    (hV2 : ∀ i : Fin 4, MemLp (rareDirectionalDerivative (Pi.single i 1)
      (rareDirectionalDerivative (Pi.single i 1) v)) 2 volume)
    (hF : MemLp F 2 volume) (hEq : ∀ x, v x+rareStrongNegLaplacian v x = F x)
    {a r : ℝ} (ha : 0 < a) (hr : 1 < r) (hr₂ : r ≤ 2) :
    Real.sqrt sobolevSq * Real.sqrt (∫ x,(rareShiftPower a (r/2) (v x))^4) ≤
      (r^2/(4*(r-1)))*(∫ x,F x*rareShiftPower a (r-1) (v x)) := by
  let e (i : Fin 4) : Coordinates 4 := Pi.single i 1
  let D (i : Fin 4) (g : Coordinates 4 → ℝ) := rareDirectionalDerivative (e i) g
  let P := rareShiftPower a (r-1) ∘ v
  let W := rareShiftPower a (r/2) ∘ v
  let c := r^2/(4*(r-1))
  have hrW : 0 ≤ r/2 := by linarith only [hr]
  have hrW₁ : r/2 ≤ 1 := by linarith only [hr₂]
  have hrP : 0 ≤ r-1 := by linarith only [hr]
  have hrP₁ : r-1 ≤ 1 := by linarith only [hr₂]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hP : ContDiff ℝ ∞ P := rareShiftPower_contDiff_comp ha hv hv₀
  have hW : ContDiff ℝ ∞ W := rareShiftPower_contDiff_comp ha hv hv₀
  have hP₂ : MemLp P 2 volume := memLp_shiftPower_two ha hrP hrP₁ hv hv₀ hv₂
  have hW₂ : MemLp W 2 volume := memLp_shiftPower_two ha hrW hrW₁ hv hv₀ hv₂
  have hDP (i : Fin 4) : MemLp (D i P) 2 volume :=
    memLp_directional_shiftPower_two ha hrP hrP₁ hv hv₀ (e i) (hV1 i)
  have hDW (i : Fin 4) : MemLp (D i W) 2 volume :=
    memLp_directional_shiftPower_two ha hrW hrW₁ hv hv₀ (e i) (hV1 i)
  have hWeak : hasWeakGradient4 W (fun i => D i W) := by
    intro i f hf hC
    exact integral_directionalDerivative_mul_test_eq hW hf hC (e i)
  have hTal := (hSobolev W _ hW₂ hDW hWeak).2
  have hSq (i : Fin 4) (x : Coordinates 4) : (D i W x)^2 = c*(D i v x*D i P x) := by
    change (rareDirectionalDerivative (e i) (rareShiftPower a (r/2) ∘ v) x)^2 =
      c*(D i v x*rareDirectionalDerivative (e i) (rareShiftPower a (r-1) ∘ v) x)
    rw [rareDirectionalDerivative_shiftPower ha hv hv₀,rareDirectionalDerivative_shiftPower ha hv hv₀,
      mul_pow,rareShiftPowerSlope_square_relation ha hr (hv₀ x)]
    dsimp only [c,D]
    ring
  have hPart (i : Fin 4) : (∫ x,D i v x*D i P x) = -(∫ x,D i (D i v) x*P x) :=
    integral_directionalDerivative_mul_global_eq (rareDirectionalDerivative_contDiff hv (e i))
      hP (e i) (hV1 i) hP₂ (hV2 i) (hDP i)
  have hInt (i : Fin 4) : Integrable (fun x => D i (D i v) x*P x) := (hV2 i).integrable_mul hP₂
  have hEnergy : gradientEnergy4 (fun i => D i W) = c*(∫ x,rareStrongNegLaplacian v x*P x) := by
    unfold gradientEnergy4
    simp_rw [hSq,integral_const_mul,← Finset.mul_sum,hPart,Finset.sum_neg_distrib]
    congr 1
    change -(∑ i : Fin 4,∫ x,D i (D i v) x*P x) = ∫ x,(-∑ i : Fin 4,D i (D i v) x)*P x
    simp_rw [neg_mul,Finset.sum_mul,integral_neg,integral_finset_sum _ (fun i _ => hInt i)]
  have hEq' (x : Coordinates 4) : rareStrongNegLaplacian v x = F x-v x :=
    eq_sub_of_add_eq' (hEq x)
  have hI₀ : Integrable (fun x => F x*P x) := hF.integrable_mul hP₂
  have hI₁ : Integrable (fun x => v x*P x) := hv₂.integrable_mul hP₂
  have hSize : (∫ x,rareStrongNegLaplacian v x*P x) ≤ ∫ x,F x*P x := by
    simp_rw [hEq',sub_mul,integral_sub hI₀ hI₁]
    exact sub_le_self _ (integral_nonneg (fun x => mul_nonneg (hv₀ x) (rareShiftPower_nonneg ha hrP (hv₀ x))))
  rw [hEnergy] at hTal
  exact hTal.trans (mul_le_mul_of_nonneg_left hSize hc)

end FixedMass

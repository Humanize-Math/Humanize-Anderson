import FixedMass.PhysicalInverseLocal
import FixedMass.PhysicalContourGaussianTail

/-! A local linear Gaussian phase can be omitted from an inserted
observable at a cost proportional to its rare probability. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace FixedMass
noncomputable section

theorem norm_exp_real_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I)‖ ≤ |x-y| := by
  have h := norm_cexp_sub_le_of_re_nonpos
    (show (((x : ℂ)*Complex.I)).re ≤ 0 by simp [Complex.mul_re])
    (show (((y : ℂ)*Complex.I)).re ≤ 0 by simp [Complex.mul_re])
  refine h.trans_eq ?_
  rw [← sub_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem norm_integral_drop_local_gaussian_phase_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Rare : Set Ω} (hRare : MeasurableSet Rare) (X Y : Ω → ℝ) (hX : Measurable X)
    {v : ℝ≥0} (hLaw : μ.map X = gaussianReal 0 v) (hv : 0 < (v : ℝ))
    {V L : ℝ} (hV : (v : ℝ) ≤ V) (hL : 0 ≤ L)
    (θ : Ω → ℝ) (H : Ω → ℂ) (hθ₀ : ∀ p, 0 ≤ θ p)
    (hθ : ∀ p, θ p ≤ Rare.indicator (fun _ ↦ (1 : ℝ)) p)
    (hH : ∀ p, ‖H p‖ ≤ 2) :
    ‖∫ p, (Complex.exp (((Y p+X p : ℝ) : ℂ)*Complex.I)-Complex.exp ((Y p : ℂ)*Complex.I)) *
      (θ p : ℂ)*H p ∂μ‖ ≤ 2*L*μ.real Rare+8*Real.exp (-(L^2/(2*V))) := by
  let D := {p | L < |X p|}
  let rare := Rare.indicator (fun _ : Ω ↦ (1 : ℝ))
  let bad := D.indicator (fun _ : Ω ↦ (1 : ℝ))
  have hD : MeasurableSet D := measurableSet_lt measurable_const hX.abs
  have hMass : μ.real D ≤ 2*Real.exp (-(L^2/(2*V))) := by
    have hMeas : MeasurableSet {t : ℝ | L < |t|} := measurableSet_lt measurable_const continuous_abs.measurable
    rw [show μ.real D = (gaussianReal 0 v).real {t : ℝ | L < |t|} by
      rw [← hLaw,Measure.real_def,Measure.real_def,Measure.map_apply hX hMeas]
      rfl]
    exact measureReal_centeredGaussian_large_coordinate_le hv hV hL
  have hInt : Integrable (fun p ↦ 2*L*rare p+4*bad p) μ :=
    (((integrable_const (1 : ℝ)).indicator hRare).const_mul (2*L)).add
      (((integrable_const (1 : ℝ)).indicator hD).const_mul 4)
  have hPoint (p : Ω) : ‖(Complex.exp (((Y p+X p : ℝ) : ℂ)*Complex.I)-
      Complex.exp ((Y p : ℂ)*Complex.I))*(θ p : ℂ)*H p‖ ≤ 2*L*rare p+4*bad p := by
    have hθ₁ : θ p ≤ 1 := (hθ p).trans (by by_cases hp : p ∈ Rare <;> simp [hp])
    have hRare₀ : 0 ≤ rare p := indicator_nonneg (fun _ _ ↦ zero_le_one) p
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hθ₀ p)]
    by_cases h : p ∈ D
    · have hExp : ‖Complex.exp (((Y p+X p : ℝ) : ℂ)*Complex.I)-Complex.exp ((Y p : ℂ)*Complex.I)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [Complex.norm_exp,Complex.norm_exp]
        norm_num [Complex.mul_re]
      rw [show bad p = 1 from indicator_of_mem h _,mul_one]
      have hAux : ‖Complex.exp (((Y p+X p : ℝ) : ℂ)*Complex.I)-
          Complex.exp ((Y p : ℂ)*Complex.I)‖*θ p*‖H p‖ ≤ 4 := by
        calc
          _ ≤ (2 : ℝ)*1*2 := mul_le_mul
            (mul_le_mul hExp hθ₁ (hθ₀ p) (by norm_num)) (hH p) (norm_nonneg _) (by norm_num)
          _ = _ := by norm_num
      exact hAux.trans (le_add_of_nonneg_left (by positivity))
    · have hExp : ‖Complex.exp (((Y p+X p : ℝ) : ℂ)*Complex.I)-Complex.exp ((Y p : ℂ)*Complex.I)‖ ≤ L :=
        (norm_exp_real_I_sub_le (Y p+X p) (Y p)).trans (by rw [add_sub_cancel_left]; exact le_of_not_gt h)
      rw [show bad p = 0 from indicator_of_not_mem h _,mul_zero,add_zero]
      calc
        _ ≤ L*rare p*2 := mul_le_mul (mul_le_mul hExp (hθ p) (hθ₀ p) hL)
          (hH p) (norm_nonneg _) (mul_nonneg hL hRare₀)
        _ = _ := by ring
  refine (norm_integral_le_of_norm_le hInt (ae_of_all _ hPoint)).trans ?_
  have hAdd := integral_add (((integrable_const (1 : ℝ)).indicator hRare).const_mul (2*L))
    (((integrable_const (1 : ℝ)).indicator hD).const_mul 4 : Integrable _ μ)
  simp only [Pi.add_apply] at hAdd
  change (∫ p, 2*L*rare p+4*bad p ∂μ) ≤ _
  have hRareMass : (∫ p, rare p ∂μ) = μ.real Rare := integral_indicator_one hRare
  have hBadMass : (∫ p, bad p ∂μ) = μ.real D := integral_indicator_one hD
  rw [hAdd,integral_const_mul,integral_const_mul]
  change 2*L*(∫ p, rare p ∂μ)+4*(∫ p, bad p ∂μ) ≤ _
  rw [hRareMass,hBadMass]
  linarith only [hMass]

end
end FixedMass

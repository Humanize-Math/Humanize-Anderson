import FixedMass.RareMorreyHeat
import FixedMass.RareComplexKernelSchur

/-! Euclidean heat flow at bounded positive times preserves the
exponential L² weight used for a localized rare inverse image. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3700000 in
theorem rareEuclideanHeatFn_weighted_sq_le
    {β t T : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) (hT : t ≤ T) (u : EuclideanRealL2)
    (hu : Integrable (fun y : Coordinates 4 ↦ (Real.exp (β*‖y‖)*u y)^2)) :
    let B := 4*Real.exp (2*β^2*T)
    let f (x : Coordinates 4) := Real.exp (β*‖x‖)*rareEuclideanHeatFn t u x
    Integrable (fun x ↦ (f x)^2) ∧
      (∫ x,(f x)^2) ≤ B^2*(∫ y : Coordinates 4,(Real.exp (β*‖y‖)*u y)^2) := by
  intro B f
  let U (y : Coordinates 4) := Real.exp (β*‖y‖)*u y
  let K (z : Coordinates 4 × Coordinates 4) :=
    ((Real.exp (β*(‖z.1‖-‖z.2‖))*euclideanHeat4 t (z.1-z.2):ℝ):ℂ)
  let k (z : Coordinates 4 × Coordinates 4) := B*euclideanHeat4 (2*t) (z.1-z.2)
  have hB : 0 < B := mul_pos (by norm_num) (Real.exp_pos _)
  have ht' : 0 < 2*t := by positivity
  have hk : Measurable k := ((euclideanHeat4_measurable (2*t)).comp (measurable_fst.sub measurable_snd)).const_mul _
  have hKm : Measurable K :=
    Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp ((measurable_fst.norm.sub measurable_snd.norm).const_mul β)).mul
        ((euclideanHeat4_measurable t).comp (measurable_fst.sub measurable_snd)))
  have hDom (z : Coordinates 4 × Coordinates 4) : ‖K z‖ ≤ k z := by
    let d := z.1-z.2
    have hX : ‖z.1‖-‖z.2‖ ≤ ‖d‖ := norm_sub_norm_le _ _
    have hD := rare_norm_sq_le_squareSum d
    have hSquare := sq_nonneg (‖d‖-4*β*t)
    have hBound : β*‖d‖ ≤ squareSum d/(8*t)+2*β^2*t := by
      have hh : β*‖d‖-2*β^2*t ≤ squareSum d/(8*t) :=
        (le_div_iff₀ (show 0 < 8*t by positivity)).mpr (by nlinarith only [hSquare,hD])
      linarith only [hh]
    have hExp : β*(‖z.1‖-‖z.2‖)-squareSum d/(4*t) ≤ 2*β^2*T-squareSum d/(4*(2*t)) := by
      rw [show (4:ℝ)*(2*t) = 8*t by ring,show squareSum d/(4*t) = 2*(squareSum d/(8*t)) by ring]
      linarith only [hBound,mul_le_mul_of_nonneg_left hX hβ,
        mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2*β^2)]
    dsimp only [K,k,B]
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (euclideanHeat4_nonneg _ _))]
    change Real.exp (β*(‖z.1‖-‖z.2‖))*euclideanHeat4 t d ≤ (4*Real.exp (2*β^2*T))*euclideanHeat4 (2*t) d
    unfold euclideanHeat4
    have hNormFactor : 4*((4*Real.pi*(2*t))^2)⁻¹ = ((4*Real.pi*t)^2)⁻¹ := by
      field_simp [Real.pi_ne_zero,ht.ne']
      <;> ring
    have hExpA : Real.exp (β*(‖z.1‖-‖z.2‖))*Real.exp (-squareSum d/(4*t)) =
        Real.exp (β*(‖z.1‖-‖z.2‖)-squareSum d/(4*t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hExpB : Real.exp (2*β^2*T)*Real.exp (-squareSum d/(4*(2*t))) =
        Real.exp (2*β^2*T-squareSum d/(4*(2*t))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ((4*Real.pi*t)^2)⁻¹*(Real.exp (β*(‖z.1‖-‖z.2‖))*Real.exp (-squareSum d/(4*t))) := by ring
      _ = ((4*Real.pi*t)^2)⁻¹*Real.exp (β*(‖z.1‖-‖z.2‖)-squareSum d/(4*t)) := by rw [hExpA]
      _ ≤ ((4*Real.pi*t)^2)⁻¹*Real.exp (2*β^2*T-squareSum d/(4*(2*t))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
      _ = _ := by rw [← hExpB,← hNormFactor]; ring
  have hDb (z : Coordinates 4 × Coordinates 4) : k z ≤ B*((4*Real.pi*(2*t))^2)⁻¹ := by
    change B*euclideanHeat4 (2*t) (z.1-z.2) ≤ _
    unfold euclideanHeat4
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (squareSum_nonneg _)) (by positivity)))) hB.le
  have hKI₁ (x : Coordinates 4) : Integrable (fun y ↦ k (x,y)) :=
    ((euclideanHeat4_integrable ht').comp_sub_left x).const_mul _
  have hKI₂ (y : Coordinates 4) : Integrable (fun x ↦ k (x,y)) :=
    ((euclideanHeat4_integrable ht').comp_sub_right y).const_mul _
  have hRow (x : Coordinates 4) : (∫ y,k (x,y)) ≤ B := by
    change (∫ y,B*euclideanHeat4 (2*t) (x-y)) ≤ B
    rw [integral_const_mul,integral_sub_left_eq_self,euclideanHeat4_integral ht',mul_one]
  have hCol (y : Coordinates 4) : (∫ x,k (x,y)) ≤ B := by
    change (∫ x,B*euclideanHeat4 (2*t) (x-y)) ≤ B
    rw [integral_const_mul,integral_sub_right_eq_self,euclideanHeat4_integral ht',mul_one]
  have hUm : Measurable U := (Real.continuous_exp.measurable.comp (measurable_norm.const_mul β)).mul
    (Lp.stronglyMeasurable u).measurable
  obtain ⟨_,hGI,hG⟩ := integral_sq_apply_complex_kernel_le_of_schur hKm hk hDom hDb hB
    hKI₁ (.of_forall hKI₂) hRow (.of_forall hCol) hUm hu
  let G (x : Coordinates 4) := ∫ y,K (x,y)*(U y:ℂ)
  have he (x : Coordinates 4) : G x = (f x:ℂ) := by
    change (∫ y,K (x,y)*(U y:ℂ)) =
      (Real.exp (β*‖x‖)*∫ y,euclideanHeat4 t (x-y)*u y:ℝ)
    rw [Complex.ofReal_mul,← integral_complex_ofReal,← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      dsimp only [K,U]
      rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
      congr 1
      calc
        _ = (Real.exp (β*(‖x‖-‖y‖))*Real.exp (β*‖y‖))*(euclideanHeat4 t (x-y)*u y) := by ring
        _ = _ := by rw [← Real.exp_add,show β*(‖x‖-‖y‖)+β*‖y‖ = β*‖x‖ by ring]
  have hEq : (fun x ↦ ‖G x‖^2) = fun x ↦ (f x)^2 := by
    funext x
    rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hEq] at hGI hG
  exact ⟨hGI,hG⟩

end FixedMass

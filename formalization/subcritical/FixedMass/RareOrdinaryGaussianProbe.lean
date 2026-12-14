import FixedMass.RareHeatLInf
import FixedMass.RareCenteredPhysicalHeatVector

/-! Actual Euclidean Gaussian sources have the exponential L²
localization required by the weak screened inverse limit. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩

private theorem ordinary_norm_sq_le_squareSum (x : Coordinates 4) : ‖x‖^2 ≤ squareSum x := by
  have h : ‖x‖ ≤ Real.sqrt (squareSum x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ by
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) (squareSum_nonneg _)).2
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j ↦ (x j)^2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (squareSum_nonneg _))

theorem euclideanHeat4_le_exp_distance {τ a : ℝ} (hτ : 0 < τ) (x z : Coordinates 4) :
    euclideanHeat4 τ (x-z) ≤ (((4*Real.pi*τ)^2)⁻¹*Real.exp (τ*a^2))*Real.exp (-a*dist z x) := by
  have hN : (dist z x)^2 ≤ squareSum (x-z) := by
    rw [dist_comm,dist_eq_norm]
    exact ordinary_norm_sq_le_squareSum _
  have h := sq_nonneg (dist z x-2*τ*a)
  have he : -(squareSum (x-z))/(4*τ) ≤ τ*a^2-a*dist z x := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [h,hN]
  unfold euclideanHeat4
  rw [mul_assoc (((4*Real.pi*τ)^2)⁻¹),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he.trans_eq (by ring))) (by positivity)

theorem euclideanHeat4_le_exp_distance_doubled {τ a : ℝ} (hτ : 0 < τ) (x z : Coordinates 4) :
    euclideanHeat4 τ (x-z) ≤ (4*Real.exp (2*τ*a^2))*Real.exp (-a*dist z x)*
      euclideanHeat4 (2*τ) (x-z) := by
  have hN : (dist z x)^2 ≤ squareSum (x-z) := by
    rw [dist_comm,dist_eq_norm]
    exact ordinary_norm_sq_le_squareSum _
  have h := sq_nonneg (dist z x-4*τ*a)
  have he : -(squareSum (x-z))/(8*τ) ≤ 2*τ*a^2-a*dist z x := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [h,hN]
  calc
    _ = (4*Real.exp (-(squareSum (x-z))/(8*τ)))*euclideanHeat4 (2*τ) (x-z) := by
      rw [euclideanHeat4,euclideanHeat4]
      have hC : 4*((4*Real.pi*(2*τ))^2)⁻¹ = ((4*Real.pi*τ)^2)⁻¹ := by
        field_simp [Real.pi_ne_zero,hτ.ne'] <;> ring
      rw [show 4*Real.exp (-(squareSum (x-z))/(8*τ)) *
          (((4*Real.pi*(2*τ))^2)⁻¹*Real.exp (-squareSum (x-z)/(4*(2*τ)))) =
          (4*((4*Real.pi*(2*τ))^2)⁻¹)*
            (Real.exp (-(squareSum (x-z))/(8*τ))*Real.exp (-squareSum (x-z)/(4*(2*τ)))) by ring,
        hC,← Real.exp_add]
      congr 2
      field_simp [hτ.ne'] <;> ring
    _ ≤ _ := by
      rw [mul_assoc (4:ℝ) (Real.exp (2*τ*a^2)) (Real.exp (-a*dist z x)),← Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he.trans_eq (by ring))) (by norm_num))
        (euclideanHeat4_nonneg _ _)

theorem exists_euclideanHeat4_mul_L2 {τ a : ℝ} (hτ : 0 < τ) (x : Coordinates 4) (h : EuclideanRealL2) :
    ∃ f : EuclideanRealL2, (⇑f =ᵐ[volume] fun z ↦ euclideanHeat4 τ (x-z)*h z) ∧
      ∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖f z‖ ≤
        (((4*Real.pi*τ)^2)⁻¹*Real.exp (τ*a^2))*Real.exp (-a*dist z x)*‖h z‖ := by
  let k (z : Coordinates 4) := euclideanHeat4 τ (x-z)
  let f (z : Coordinates 4) := k z*h z
  have hK : Measurable k := (euclideanHeat4_measurable τ).comp (measurable_const.sub measurable_id)
  have hf : MemLp f 2 volume := by
    apply ((Lp.memLp h).norm.const_mul (((4*Real.pi*τ)^2)⁻¹)).mono'
      (hK.aestronglyMeasurable.mul (Lp.memLp h).aestronglyMeasurable)
    filter_upwards with z
    change ‖k z*h z‖ ≤ ((4*Real.pi*τ)^2)⁻¹*‖h z‖
    rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (rareEuclideanHeat_bound hτ.le _) (norm_nonneg _)
  refine ⟨hf.toLp f,hf.coeFn_toLp,?_⟩
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz,norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (euclideanHeat4_le_exp_distance hτ x z) (norm_nonneg _)

theorem memLp_four_of_euclideanHeat4_coe {τ : ℝ} (hτ : 0 < τ) (x : Coordinates 4) (f : EuclideanRealL2)
    (hf : ⇑f =ᵐ[volume] fun z ↦ euclideanHeat4 τ (x-z)) : MemLp (⇑f) 4 volume := by
  let D := ((4*Real.pi*τ)^2)⁻¹
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hFour : Integrable (fun z ↦ ‖f z‖ ^ (4:ℕ)) := by
    refine ((rareEuclideanL2_integrable_sq f).const_mul (D^2)).mono'
      (((Lp.memLp f).aestronglyMeasurable.norm).pow 4) ?_
    filter_upwards [hf] with z hz
    have hF : ‖f z‖ ≤ D := by
      rw [hz,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
      exact rareEuclideanHeat_bound hτ.le _
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg ‖f z‖)
    change ‖‖f z‖^4‖ ≤ D^2*(f z)^2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have hSq : ‖f z‖^2 = (f z)^2 := by rw [Real.norm_eq_abs,sq_abs]
    have hPow : ‖f z‖^4 = ‖f z‖^2*‖f z‖^2 := by ring
    rw [hPow,← hSq]
    exact h
  apply (integrable_norm_rpow_iff (Lp.memLp f).aestronglyMeasurable
      (show (4:ℝ≥0∞) ≠ 0 by norm_num) (show (4:ℝ≥0∞) ≠ ∞ by simp)).1
  have hExp : ((4:ℝ≥0∞)).toReal = ((4:ℕ):ℝ) := by norm_num
  simpa only [hExp,Real.rpow_natCast] using hFour

set_option maxHeartbeats 1300000 in
theorem abs_integral_euclideanHeat4_potential_pair_le {τ γ : ℝ} (hτ : 0 < τ)
    (x y : Coordinates 4) (h : EuclideanRealL2) :
    let D := (4*Real.exp (2*τ*γ^2))*(((4*Real.pi*τ)^2)⁻¹*Real.exp (τ*γ^2))
    |∫ z, euclideanHeat4 τ (x-z)*h z*euclideanHeat4 τ (y-z)| ≤
      (D/(4*Real.pi*(2*τ)))*Real.exp (-γ*dist x y)*‖h‖ := by
  intro D
  let absMem := (Lp.memLp h).norm
  let u := absMem.toLp (fun z ↦ ‖h z‖)
  have hu : ⇑u =ᵐ[(volume : Measure (Coordinates 4))] fun z ↦ ‖h z‖ := absMem.coeFn_toLp
  have hNorm : ‖u‖ ≤ ‖h‖ := by
    rw [← one_mul ‖h‖]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hu] with z hz
    rw [hz,Real.norm_of_nonneg (norm_nonneg _),one_mul]
  let f (z : Coordinates 4) := euclideanHeat4 τ (x-z)*h z*euclideanHeat4 τ (y-z)
  let W (z : Coordinates 4) := euclideanHeat4 (2*τ) (x-z)*u z
  have hW : Integrable W := rareEuclideanHeatFn_integrable_row (by positivity) u x
  have hMeas : AEStronglyMeasurable f volume :=
    ((((euclideanHeat4_measurable τ).comp (measurable_const.sub measurable_id)).mul
      (Lp.stronglyMeasurable h).measurable).mul
      ((euclideanHeat4_measurable τ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hProd : ∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖f z‖ ≤ (D*Real.exp (-γ*dist x y))*W z := by
    filter_upwards [hu] with z hz
    have hX := euclideanHeat4_le_exp_distance_doubled (a := |γ|) hτ x z
    have hY := euclideanHeat4_le_exp_distance (a := |γ|) hτ y z
    have hT : Real.exp (-|γ| * dist z x)*Real.exp (-|γ| * dist z y) ≤ Real.exp (-γ*dist x y) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      have h := dist_triangle x z y
      rw [dist_comm x z] at h
      have h₁ := mul_le_mul_of_nonneg_left h (abs_nonneg γ)
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self γ) (dist_nonneg : 0 ≤ dist x y)
      nlinarith only [h₁,h₂]
    have hD₁ : 0 ≤ 4*Real.exp (2*τ*|γ|^2) := by positivity
    have hD₂ : 0 ≤ ((4*Real.pi*τ)^2)⁻¹*Real.exp (τ*|γ|^2) := by positivity
    have hHeat := mul_le_mul hX hY (euclideanHeat4_nonneg _ _)
      (mul_nonneg (by positivity) (euclideanHeat4_nonneg _ _))
    change ‖euclideanHeat4 τ (x-z)*h z*euclideanHeat4 τ (y-z)‖ ≤
      (D*Real.exp (-γ*dist x y))*(euclideanHeat4 (2*τ) (x-z)*u z)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _),
      Real.norm_of_nonneg (euclideanHeat4_nonneg _ _),hz]
    calc
      _ = (euclideanHeat4 τ (x-z)*euclideanHeat4 τ (y-z))*‖h z‖ := by ac_rfl
      _ ≤ ((4*Real.exp (2*τ*|γ|^2))*Real.exp (-|γ| * dist z x)*euclideanHeat4 (2*τ) (x-z)*
        ((((4*Real.pi*τ)^2)⁻¹*Real.exp (τ*|γ|^2))*Real.exp (-|γ| * dist z y)))*‖h z‖ :=
          mul_le_mul_of_nonneg_right hHeat (norm_nonneg _)
      _ = D*(Real.exp (-|γ| * dist z x)*Real.exp (-|γ| * dist z y))*(euclideanHeat4 (2*τ) (x-z)*‖h z‖) := by
        dsimp only [D]
        rw [sq_abs]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity))
        (mul_nonneg (euclideanHeat4_nonneg _ _) (norm_nonneg _))
  have hW' := hW.const_mul (D*Real.exp (-γ*dist x y))
  have hI := hW'.mono' hMeas hProd
  have hInt : (∫ z, W z) ≤ ‖h‖/(4*Real.pi*(2*τ)) := by
    have h := (le_abs_self (rareEuclideanHeatFn (2*τ) u x)).trans
      (rareEuclideanHeatFn_norm_le_inverse_time (by positivity) u x)
    exact h.trans (div_le_div_of_nonneg_right hNorm (by positivity))
  calc
    _ ≤ ∫ z, ‖f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (D*Real.exp (-γ*dist x y))*W z := integral_mono_ae hI.norm hW' hProd
    _ = (D*Real.exp (-γ*dist x y))*(∫ z, W z) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hInt (by positivity)).trans_eq (by ring)

end FixedMass

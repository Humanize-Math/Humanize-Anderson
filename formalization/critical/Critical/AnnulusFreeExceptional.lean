import Critical.AnnulusEvenBound
import Critical.AnnulusFreeApertureCash

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Real
set_option maxHeartbeats 510000

theorem second_of_exception {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup V] {F : Ω → V}
    {E : Set Ω} {D M C B : ℝ} (hE : MeasurableSet E) (hd : μ.real E ≤ D)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hf : AEStronglyMeasurable F μ)
    (he : ∀ᵐ z ∂μ, z ∉ E → ‖F z‖ ≤ C/2) (ha : ∀ z, ‖F z‖ ≤ M)
    (hl : D * M^2 ≤ (B/2)^2) :
    Even.Bound μ 2 F ((C+B)/2) := by
  let G (z : Ω) := (C/2)^2 + E.indicator (fun _ => M^2) z
  have hg : Integrable G μ :=
    (integrable_const _).add ((integrable_const _).indicator hE)
  have hu : ∀ᵐ z ∂μ, ‖F z‖^2 ≤ G z := by
    filter_upwards [he] with z hz
    unfold G
    by_cases h : z ∈ E
    · rw [indicator_of_mem h]
      exact (pow_le_pow_left₀ (norm_nonneg _) (ha z) 2).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    rw [indicator_of_not_mem h,add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz h) _
  have hi : Integrable (fun z => ‖F z‖^2) μ := hg.mono' (hf.norm.pow 2) (by
    filter_upwards [hu] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz)
  refine Even.Bound.of_moment (by decide) (by positivity) hf hi
    ((integral_mono_ae hi hg hu).trans ?_)
  unfold G
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hE),
    integral_const,measureReal_univ_eq_one,one_smul,integral_indicator hE,setIntegral_const,smul_eq_mul]
  nlinarith only [(mul_le_mul_of_nonneg_right hd (sq_nonneg M)).trans hl,
    mul_nonneg hc hb]

theorem budget_exception {A P c g D : ℝ} (ha : 1 ≤ A)
    (hp : 0 ≤ P) (hc : 0 < c) (hu : c ≤ exp A)
    (hg : 0 < g) (ht : g ≤ 1) (hd : 0 ≤ D) :
    let M := exp ((P+18)*A)
    D * (exp ((P+24)*A))^2 ≤ (sqrt (D*M/(c/8*g/2))*M/2)^2 := by
  intro M
  have hm : 0 < M := exp_pos _
  have hi : 4*(c/8*g/2)*(exp ((P+24)*A))^2 ≤ M^3 := by
    have hu' : 4*(c/8*g/2) ≤ exp A := by
      linarith only [mul_le_of_le_one_right hc.le ht,hu,hc]
    refine (mul_le_mul_of_nonneg_right hu' (sq_nonneg _)).trans ?_
    unfold M
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    nlinarith only [ha,mul_nonneg hp (zero_le_one.trans ha)]
  rw [div_pow,mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2^2),le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hi hd using 1 <;> ring

end Critical.Tangent.FreeSum

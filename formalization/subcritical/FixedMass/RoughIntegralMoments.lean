import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! A probability mixture of local envelopes preserves a uniform moment
bound with a constant independent of the moment order. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

theorem eLpNorm_nonneg_nat_le_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {B : ℝ} (hB : 0 ≤ B) {p : ℕ} (hp : 0 < p) (hInt : Integrable (fun ω ↦ X ω ^ p) P) :
    eLpNorm X p P ≤ ENNReal.ofReal B ↔ (∫ ω, X ω ^ p ∂P) ≤ B ^ p := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hI₀ : 0 ≤ ∫ ω, X ω ^ p ∂P := integral_nonneg (fun ω ↦ pow_nonneg (hX ω) _)
  have hLp : eLpNorm X p P = ENNReal.ofReal (∫ ω, X ω ^ p ∂P) ^ (1 / (p : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _),ENNReal.toReal_natCast]
    simp_rw [ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm,Real.norm_of_nonneg (hX _),← ENNReal.ofReal_pow (hX _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun ω ↦ pow_nonneg (hX ω) _)]
  have hPow : (ENNReal.ofReal (B^p)) ^ (1 / (p : ℝ)) = ENNReal.ofReal B := by
    rw [ENNReal.ofReal_pow hB, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      mul_one_div_cancel hpR.ne', ENNReal.rpow_one]
  rw [hLp,← hPow,ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hpR),ENNReal.ofReal_le_ofReal_iff (pow_nonneg hB _)]

set_option maxHeartbeats 850000 in
theorem eLpNorm_probability_integral_le_of_uniform {Ω T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω) (ν : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (F : Ω → T → ℝ) (hF : Measurable (uncurry F)) (hF₀ : ∀ ω x, 0 ≤ F ω x)
    {D B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ ω ∂P, ∀ x, F ω x ≤ D)
    {p : ℕ} (hp : 0 < p) (hMom : ∀ x, eLpNorm (fun ω ↦ F ω x) p P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ ∫ x, F ω x ∂ν) p P ≤ ENNReal.ofReal B := by
  let Z (ω : Ω) : ℝ := ∫ x, F ω x ∂ν
  let H (q : Ω × T) : ℝ := (F q.1 q.2)^p
  have hFν (ω : Ω) : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
  have hFP (x : T) : Measurable (fun ω ↦ F ω x) := hF.comp (measurable_id.prodMk measurable_const)
  have hZ : Measurable Z := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hZ₀ (ω : Ω) : 0 ≤ Z ω := integral_nonneg (hF₀ ω)
  have hZb : ∀ᵐ ω ∂P, Z ω ≤ D := hBound.mono fun ω hω ↦ by
    have hN : ‖Z ω‖ ≤ D * ν.real univ :=
      norm_integral_le_of_norm_le_const (μ := ν) (f := F ω) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hF₀ ω x)]; exact hω x)
    rwa [Real.norm_of_nonneg (hZ₀ ω),measureReal_univ_eq_one,mul_one] at hN
  have hIZ : Integrable (fun ω ↦ Z ω ^ p) P := by
    refine (integrable_const (D^p)).mono' (hZ.pow_const _).aestronglyMeasurable (hZb.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hZ₀ ω) _)]
    exact pow_le_pow_left₀ (hZ₀ ω) hω _
  have hIntegrable : Integrable H (P.prod ν) := by
    refine (integrable_const (D^p)).mono' (hF.pow_const _).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hBound] with q hq
    change ‖(F q.1 q.2)^p‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (hF₀ q.1 q.2) _)]
    exact pow_le_pow_left₀ (hF₀ q.1 q.2) (hq q.2) _
  have hJensen : ∀ᵐ ω ∂P, Z ω ^ p ≤ ∫ x, F ω x ^ p ∂ν := hBound.mono fun ω hω ↦ by
    have hInt : Integrable (F ω) ν := (integrable_const D).mono' (hFν ω).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hF₀ ω x)]; exact hω x)
    have hIntP : Integrable (fun x ↦ F ω x ^ p) ν :=
      (integrable_const (D^p)).mono' ((hFν ω).pow_const _).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hF₀ ω x) _)]
        exact pow_le_pow_left₀ (hF₀ ω x) (hω x) _)
    exact (convexOn_pow (𝕜 := ℝ) p).map_integral_le (continuous_id.pow p).continuousOn isClosed_Ici
      (.of_forall (hF₀ ω)) hInt hIntP
  have hVar (x : T) : (∫ ω, F ω x ^ p ∂P) ≤ B^p := by
    have hInt : Integrable (fun ω ↦ F ω x ^ p) P := (integrable_const (D^p)).mono'
      ((hFP x).pow_const _).aestronglyMeasurable (hBound.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hF₀ ω x) _)]
        exact pow_le_pow_left₀ (hF₀ ω x) (hω x) _)
    exact (eLpNorm_nonneg_nat_le_iff P (fun ω ↦ hF₀ ω x) hB hp hInt).1 (hMom x)
  apply (eLpNorm_nonneg_nat_le_iff P hZ₀ hB hp hIZ).2
  calc
    _ ≤ ∫ ω, ∫ x, H (ω,x) ∂ν ∂P := integral_mono_ae hIZ hIntegrable.integral_prod_left hJensen
    _ = ∫ x, ∫ ω, H (ω,x) ∂P ∂ν := integral_integral_swap hIntegrable
    _ ≤ ∫ _ : T, B^p ∂ν := integral_mono hIntegrable.integral_prod_right (integrable_const _) hVar
    _ = _ := by rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem eLpNorm_integral_le_of_uniform {Ω T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω) (ν : Measure T)
    [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (F : Ω → T → ℝ) (hF : Measurable (uncurry F)) (hF₀ : ∀ ω x, 0 ≤ F ω x)
    {D B : ℝ} (hB : 0 ≤ B) (hBound : ∀ᵐ ω ∂P, ∀ x, F ω x ≤ D)
    {p : ℕ} (hp : 0 < p) (hMom : ∀ x, eLpNorm (fun ω ↦ F ω x) p P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ ∫ x, F ω x ∂ν) p P ≤ ENNReal.ofReal (ν.real univ * B) := by
  by_cases hν : ν = 0
  · simp [hν,Measure.real_def]
  have hM₀ : ν univ ≠ 0 := by
    intro h
    apply hν
    ext s _
    rw [show (0 : Measure T) s = 0 by simp]
    exact le_antisymm ((measure_mono (subset_univ s)).trans_eq h) (zero_le _)
  have hMTop : ν univ ≠ ⊤ := measure_ne_top _ _
  let ρ := (ν univ)⁻¹ • ν
  letI : IsProbabilityMeasure ρ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hM₀ hMTop]⟩
  have hνρ : ν univ • ρ = ν := by
    dsimp only [ρ]
    rw [← smul_assoc, smul_eq_mul, ENNReal.mul_inv_cancel hM₀ hMTop, one_smul]
  have hInt : (fun ω ↦ ∫ x, F ω x ∂ν) = ν.real univ • (fun ω ↦ ∫ x, F ω x ∂ρ) := by
    funext ω
    have h := integral_smul_measure (μ := ρ) (F ω) (ν univ)
    rwa [hνρ] at h
  have hLp := eLpNorm_probability_integral_le_of_uniform P ρ F hF hF₀ hB hBound hp hMom
  have hM : 0 ≤ ν.real univ := ENNReal.toReal_nonneg
  rw [hInt, eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hM]
  exact (mul_le_mul_left' hLp _).trans_eq (ENNReal.ofReal_mul hM).symm

end FixedMass

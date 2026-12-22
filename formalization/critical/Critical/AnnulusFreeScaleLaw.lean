import Critical.AnnulusFreeAdjust

/-! Local averaging with a finite, non-normalized offset law.
Use the normalizing constant inside each local moment estimate. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 320000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {B : ℝ} {Y : Γ → Ω → ℝ}


theorem average_scaled [IsFiniteMeasure ν] [SFinite μ]
    {U : Set Γ} (hu : MeasurableSet U)
    (hm : Measurable (Function.uncurry Y)) (hn : 0 ≤ B)
    (hy : ∀ t ∈ U, Bill μ (fun z => ν.real U * Y t z) B) :
    Bill μ (fun z => ∫ t in U, Y t z ∂ν) B := by
  by_cases he : ν U = 0
  · have hh (z) : (∫ t in U, Y t z ∂ν) = 0 := by
      rw [Measure.restrict_eq_zero.mpr he,integral_zero_measure]
    simp_rw [hh]
    exact ⟨hn,measurable_const, by simp⟩
  let ρ := (ν U)⁻¹ • ν.restrict U
  haveI : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ, Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul]
    exact ENNReal.inv_mul_cancel he (measure_ne_top _ _)
  let F (t : Γ) (z : Ω) := ν.real U * U.indicator (fun a => Y a z) t
  have hc : Measurable (Function.uncurry F) := by
    have eq : Function.uncurry F = fun p : Γ × Ω =>
        ν.real U * (Prod.fst ⁻¹' U).indicator (Function.uncurry Y) p := rfl
    rw [eq]
    exact measurable_const.mul (hm.indicator (measurable_fst hu))
  have ha (t : Γ) : eLpNorm (F t) 128 μ ≤ ENNReal.ofReal B := by
    by_cases h : t ∈ U
    · simp only [F,Set.indicator_of_mem h]
      exact (hy t h).bound
    simp [F,Set.indicator_of_not_mem h]
  have hx (z) : (∫ t, F t z ∂ρ) = ∫ t in U, Y t z ∂ν := by
    unfold ρ
    rw [integral_smul_measure]
    unfold F
    rw [integral_const_mul, setIntegral_indicator hu, Set.inter_self,
        ENNReal.toReal_inv,smul_eq_mul,← mul_assoc,Measure.real,
        inv_mul_cancel₀ (ENNReal.toReal_pos he (measure_ne_top _ _)).ne',one_mul]
  have hb := average_bill (ν:=ρ) (Y:=F) hc hn ha
  simpa only [hx] using hb

theorem bill_absolute {f : Ω → ℝ} (h : Bill μ f B) :
    Bill μ (fun z => |f z|) B := by
  refine ⟨h.nn,h.meas.abs,?_⟩
  simpa only [Real.norm_eq_abs] using ((eLpNorm_norm (μ:=μ) (p:=128) (f:=f)).le.trans h.bound)

theorem weighted_bill {ι : Type*} [Fintype ι] {R : ℝ} (w : ι → ℝ)
    (f : ι → Ω → ℝ) (hw : ∑ i, |w i| ≤ R) (hn : 0 ≤ B)
    (hf : ∀ i, Bill μ (f i) B) :
    Bill μ (fun z => ∑ i, w i * f i z) (R*B) := by
  refine (Bill.sum fun i => (hf i).scale (w i)).mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hw hn

end Critical.Tangent.FreeSum

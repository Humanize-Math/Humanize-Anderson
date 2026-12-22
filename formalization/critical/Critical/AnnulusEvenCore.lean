import Critical.AnnulusEvenRoute


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound


theorem indicator {S : Set α} (h : Bound (μ.restrict S) p f B) (hs : MeasurableSet S) :
    Bound μ p (S.indicator f) B :=
  ⟨h.pos,(aestronglyMeasurable_indicator_iff hs).mpr h.measured,by rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]; exact h.upper⟩

theorem limit [IsProbabilityMeasure μ] {q : ℕ} (h : Bound μ p f B) (hq : q ≤ p) :
    Bound μ q f B :=
  ⟨h.pos,h.measured,(eLpNorm_le_eLpNorm_of_exponent_le (Nat.cast_le.mpr hq) h.measured).trans h.upper⟩

theorem event_mean [IsProbabilityMeasure μ] [NormedSpace ℝ H] (h : Bound μ 128 f B)
    (S : Set α) :
    ‖∫ z in S, f z ∂μ‖ ≤ Real.sqrt (μ.real S) * B := by
  have hh := h.limit (by decide : 2 ≤ 128)
  have hh' := hh.mono_measure (Measure.restrict_le_self (s:=S))
  have ha : MemLp (fun z => ‖f z‖) 2 (μ.restrict S) := by simpa using hh'.norm.mem
  have hb : MemLp (fun _ => (1:ℝ)) 2 (μ.restrict S) := memLp_const _
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => (1:ℝ)) (g:=fun t => ‖f t‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
      (by simpa using hb) (by simpa using ha)
  simp only [one_mul,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow,Measure.real,Measure.restrict_apply_univ] at ht
  exact ((norm_integral_le_integral_norm f).trans ht).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨h.pos,hh'.moment (by decide)⟩)
      (Real.sqrt_nonneg _))

end Bound

theorem Capped.safe_mean [IsProbabilityMeasure μ] [NormedSpace ℝ H] {S : Set α}
    (h : Capped μ 128 f B) (hs : MeasurableSet S) (he : Bound (μ.restrict S) 128 f C) :
    ‖∫ z, f z ∂μ‖ ≤ C + Real.sqrt (μ.real Sᶜ)*B := by
  by_cases hi : Integrable f μ
  · have hh := (he.indicator hs).mean (by decide)
    rw [integral_indicator hs] at hh
    rw [←integral_add_compl hs hi]
    exact (norm_add_le _ _).trans (add_le_add hh ((h.bound hi.1).event_mean _))
  rw [integral_undef hi,norm_zero]
  exact add_nonneg he.pos (mul_nonneg (Real.sqrt_nonneg _) h.pos)

end Critical.Tangent.Even

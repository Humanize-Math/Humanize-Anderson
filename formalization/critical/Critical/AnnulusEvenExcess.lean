import Critical.AnnulusEvenHigh


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound



theorem shorten [IsFiniteMeasure μ] {q : ℕ} (h : Bound μ p f B)
    (hq : q ≤ p) (hn : q ≠ 0) (S : Set α) :
    Bound (μ.restrict S) q f (B * (μ.real S)^(1/(q:ℝ)-1/(p:ℝ))) := by
  have hh := h.mono_measure (Measure.restrict_le_self (s:=S))
  have he : 0 ≤ (μ.real S)^(1/(q:ℝ)-1/(p:ℝ)) := by positivity
  have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by exact_mod_cast hq : (q:ℝ≥0∞) ≤ p) hh.measured
  refine ⟨mul_nonneg h.pos he,hh.measured,hc.trans ?_⟩
  rw [Measure.restrict_apply_univ, ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    ENNReal.ofReal_mul h.pos]
  refine mul_le_mul hh.upper ?_ bot_le bot_le
  rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast Nat.pos_of_ne_zero hn)
      (by exact_mod_cast hq))),Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem short [IsFiniteMeasure μ] (h : Bound μ 256 f B)
    (S : Set α) {K : ℝ} (he : μ.real S ≤ Real.exp (-256*K)) :
    Bound (μ.restrict S) 128 f (B * Real.exp (-K)) := by
  refine (h.shorten (by decide : 128 ≤ 256) (by decide) S).mono ?_
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
    measureReal_nonneg he (by norm_num : (0:ℝ) ≤ 1/(128:ℕ)-1/(256:ℕ))).trans_eq ?_) h.pos
  rw [←Real.exp_mul]
  norm_num
  ring_nf

end Bound

theorem Capped.short [IsFiniteMeasure μ] (h : Capped μ 256 f B)
    (S : Set α) {K : ℝ} (he : μ.real S ≤ Real.exp (-256*K)) :
    Capped (μ.restrict S) 128 f (B * Real.exp (-K)) := by
  obtain ⟨Y,hY,hy⟩ := h
  exact ⟨Y,hY.short S he,ae_mono Measure.restrict_le_self hy⟩

end Critical.Tangent.Even


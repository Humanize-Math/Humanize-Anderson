import Critical.AnnulusEvenRegion
import Critical.AnnulusAvgMoments

/-! Homogeneous moment bounds. A single exponent is retained through
finite sums, averaging over offsets and the local Gaussian primitive. -/
noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

structure Bound (μ : Measure α) (p : ℕ) (f : α → H) (B : ℝ) : Prop where
  pos : 0 ≤ B
  measured : AEStronglyMeasurable f μ
  upper : eLpNorm f p μ ≤ ENNReal.ofReal B

namespace Bound

theorem mem (h : Bound μ p f B) : MemLp f p μ :=
  ⟨h.measured,h.upper.trans_lt ENNReal.ofReal_lt_top⟩

theorem of_moment (hp : p ≠ 0) (hb : 0 ≤ B) (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun z => ‖f z‖ ^ p) μ)
    (hc : (∫ z, ‖f z‖^p ∂μ) ≤ B^p) : Bound μ p f B := by
  refine ⟨hb,hf,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top _),
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast,← ofReal_norm_eq_enorm,← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hc) (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_pow hb,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hp : (p:ℝ) ≠ 0),ENNReal.rpow_one]

theorem moment (h : Bound μ p f B) (hp : p ≠ 0) : (∫ z, ‖f z‖^p ∂μ) ≤ B^p := by
  have hx := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal h.pos h.upper) p
  rw [h.mem.eLpNorm_eq_integral_rpow_norm (Nat.cast_ne_zero.mpr hp) (by simp)] at hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at hx
  have ha : 0 ≤ ∫ z, ‖f z‖^p ∂μ := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul_natCast ha,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp : (p:ℝ) ≠ 0),Real.rpow_one] at hx
  exact hx

theorem mono (h : Bound μ p f B) (hc : B ≤ C) : Bound μ p f C :=
  ⟨h.pos.trans hc,h.measured,h.upper.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem major (h : Bound μ p f B) (hg : AEStronglyMeasurable g μ)
    (hc : ∀ᵐ z ∂μ, ‖g z‖ ≤ ‖f z‖) : Bound μ p g B :=
  ⟨h.pos,hg,(eLpNorm_mono_ae hc).trans h.upper⟩

theorem mono_measure (h : Bound μ p f B) {ν : Measure α} (hl : ν ≤ μ) :
    Bound ν p f B :=
  ⟨h.pos,h.measured.mono_measure hl,(eLpNorm_mono_measure _ hl).trans h.upper⟩

theorem add (h : Bound μ p f B) {u : α → H} (e : Bound μ p u C) (hp : p ≠ 0) :
    Bound μ p (fun z => f z + u z) (B+C) := by
  refine ⟨add_nonneg h.pos e.pos,h.measured.add e.measured,?_⟩
  rw [ENNReal.ofReal_add h.pos e.pos]
  exact (eLpNorm_add_le h.measured e.measured
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)).trans (add_le_add h.upper e.upper)

theorem sub (h : Bound μ p f B) {u : α → H} (e : Bound μ p u C) (hp : p ≠ 0) :
    Bound μ p (fun z => f z - u z) (B+C) := by
  refine ⟨add_nonneg h.pos e.pos,h.measured.sub e.measured,?_⟩
  rw [ENNReal.ofReal_add h.pos e.pos]
  exact (eLpNorm_sub_le h.measured e.measured
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)).trans (add_le_add h.upper e.upper)

theorem scale [NormedSpace ℝ H] (h : Bound μ p f B) (c : ℝ) :
    Bound μ p (fun z => c • f z) (‖c‖*B) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,h.measured.const_smul c,?_⟩
  rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm_eq_enorm]
  exact (eLpNorm_const_smul c f p μ).le.trans (mul_le_mul_of_nonneg_left h.upper bot_le)

theorem norm (h : Bound μ p f B) : Bound μ p (fun z => ‖f z‖) B :=
  ⟨h.pos,h.measured.norm,by rw [eLpNorm_norm];exact h.upper⟩

theorem weighted (h : Bound μ p f B) (hc : 0 ≤ C) (hg : AEStronglyMeasurable g μ)
    (hu : ∀ᵐ z ∂μ, ‖g z‖ ≤ C*‖f z‖) : Bound μ p g (C*B) := by
  have hh := h.norm.scale C
  rw [Real.norm_of_nonneg hc] at hh
  refine hh.major hg ?_
  filter_upwards [hu] with z hz
  simpa only [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))] using hz

end Bound
end Critical.Tangent.Even

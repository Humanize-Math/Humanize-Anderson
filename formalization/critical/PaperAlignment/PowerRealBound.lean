import PaperAlignment.PowerRealMoment
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set FreeSum.RealOrder
open scoped ENNReal
set_option maxHeartbeats 480000
variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℝ} {f : α → H} {g : α → G} {B C : ℝ}

/-- The real order is 4 + |p| throughout. -/
structure MomentBound (μ : Measure α) (p : ℝ) (f : α → H) (B : ℝ) : Prop where
  pos : 0 ≤ B
  measured : AEStronglyMeasurable f μ
  upper : eLpNorm f (order p) μ ≤ ENNReal.ofReal B

namespace MomentBound

theorem mem (h : MomentBound μ p f B) : MemLp f (order p) μ :=
  ⟨h.measured,h.upper.trans_lt ENNReal.ofReal_lt_top⟩

theorem moment_integrable (h : MomentBound μ p f B) :
    Integrable (fun z => ‖f z‖ ^ power p) μ := by
  have hh := (integrable_norm_rpow_iff h.measured (order_ne p) (order_lt p)).mpr h.mem
  rwa [order_real] at hh

theorem of_moment (hb : 0 ≤ B) (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun z => ‖f z‖ ^ power p) μ)
    (hc : (∫ z, ‖f z‖ ^ power p ∂μ) ≤ B ^ power p) : MomentBound μ p f B := by
  refine ⟨hb,hf,?_⟩
  have he : MemLp f (order p) μ := by
    apply (integrable_norm_rpow_iff hf (order_ne p) (order_lt p)).mp
    rwa [order_real]
  rw [he.eLpNorm_eq_integral_rpow_norm (order_ne p) (order_lt p),order_real]
  apply ENNReal.ofReal_le_ofReal
  have hp := power_pos p
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hc (by positivity)).trans_eq ?_
  rw [←Real.rpow_mul hb,mul_inv_cancel₀ hp.ne',Real.rpow_one]

theorem moment (h : MomentBound μ p f B) : (∫ z, ‖f z‖ ^ power p ∂μ) ≤ B ^ power p := by
  have hx := Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal h.pos h.upper) (power_pos p).le
  rw [h.mem.eLpNorm_eq_integral_rpow_norm (order_ne p) (order_lt p), order_real] at hx
  have ha : 0 ≤ ∫ z, ‖f z‖ ^ power p ∂μ := integral_nonneg fun _ => by positivity
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),← Real.rpow_mul ha,
    inv_mul_cancel₀ (power_pos p).ne',Real.rpow_one] at hx

theorem mono (h : MomentBound μ p f B) (hc : B ≤ C) : MomentBound μ p f C :=
  ⟨h.pos.trans hc,h.measured,h.upper.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem major (h : MomentBound μ p f B) (hg : AEStronglyMeasurable g μ)
    (hc : ∀ᵐ z ∂μ, ‖g z‖ ≤ ‖f z‖) : MomentBound μ p g B :=
  ⟨h.pos,hg,(eLpNorm_mono_ae hc).trans h.upper⟩

theorem mono_measure (h : MomentBound μ p f B) {ν : Measure α} (hl : ν ≤ μ) :
    MomentBound ν p f B :=
  ⟨h.pos,h.measured.mono_measure hl,(eLpNorm_mono_measure _ hl).trans h.upper⟩

theorem sub (h : MomentBound μ p f B) {u : α → H} (e : MomentBound μ p u C) :
    MomentBound μ p (fun z => f z - u z) (B+C) := by
  refine ⟨add_nonneg h.pos e.pos,h.measured.sub e.measured,?_⟩
  rw [ENNReal.ofReal_add h.pos e.pos]
  exact (eLpNorm_sub_le h.measured e.measured
    (order_ge p)).trans (add_le_add h.upper e.upper)

theorem scale [NormedSpace ℝ H] (h : MomentBound μ p f B) (c : ℝ) :
    MomentBound μ p (fun z => c • f z) (‖c‖*B) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,h.measured.const_smul c,?_⟩
  rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm_eq_enorm]
  exact (eLpNorm_const_smul c f (order p) μ).le.trans (mul_le_mul_of_nonneg_left h.upper bot_le)

theorem norm (h : MomentBound μ p f B) : MomentBound μ p (fun z => ‖f z‖) B :=
  ⟨h.pos,h.measured.norm,by rw [eLpNorm_norm];exact h.upper⟩

theorem weighted (h : MomentBound μ p f B) (hc : 0 ≤ C) (hg : AEStronglyMeasurable g μ)
    (hu : ∀ᵐ z ∂μ, ‖g z‖ ≤ C*‖f z‖) : MomentBound μ p g (C*B) := by
  have hh := h.norm.scale C
  rw [Real.norm_of_nonneg hc] at hh
  refine hh.major hg ?_
  filter_upwards [hu] with z hz
  simpa only [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))] using hz

theorem zero : MomentBound μ p (fun _ => (0:H)) 0 :=
  ⟨le_rfl,aestronglyMeasurable_const, by simp⟩

theorem constant [IsProbabilityMeasure μ] {x : H} (h : ‖x‖ ≤ B) :
    MomentBound μ p (fun _ => x) B := by
  refine ⟨(norm_nonneg _).trans h,aestronglyMeasurable_const,?_⟩
  simpa only [measure_univ, ENNReal.one_rpow,one_mul,mul_one] using
    (eLpNorm_le_of_ae_bound (μ:=μ) (p:=order p) (f:=fun _ => x) (.of_forall fun _ => h))

theorem lift (h : MomentBound μ p f B)
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} (t : X → α)
    (ht : MeasurePreserving t ρ μ) :
    MomentBound ρ p (fun x => f (t x)) B := by
  refine ⟨h.pos,h.measured.comp_quasiMeasurePreserving ht.quasiMeasurePreserving,?_⟩
  exact (eLpNorm_comp_measurePreserving h.measured ht).le.trans h.upper

theorem indicator {S : Set α} (h : MomentBound (μ.restrict S) p f B) (hs : MeasurableSet S) :
    MomentBound μ p (S.indicator f) B :=
  ⟨h.pos,(aestronglyMeasurable_indicator_iff hs).mpr h.measured,by rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]; exact h.upper⟩

theorem mean [IsProbabilityMeasure μ] [NormedSpace ℝ H] (h : MomentBound μ p f B) :
    ‖∫ z, f z ∂μ‖ ≤ B := by
  have h' : Even.Bound μ 1 f B := by
    refine ⟨h.pos,h.measured,?_⟩
    simpa only [Nat.cast_one] using (eLpNorm_le_eLpNorm_of_exponent_le (order_ge p) h.measured).trans h.upper
  exact h'.mean (by decide)

end MomentBound
end Critical.Tangent.Even
end

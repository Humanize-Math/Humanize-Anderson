import PaperAlignment.CommonPhiIso
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPointsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))
  (s : ℝ) {σ : ℝ} (hσ : 0 < σ) (hu : σ < 1/32)
open Method.Vary Tangent.Even
open Method.Vary.Gauge.Shot (energy)
namespace PointKernel
variable {Z : Type} [MeasurableSpace Z]
local instance commonPhiPointsTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

def entry (T : Operator) (x : UnitTorus × UnitTorus) :=
  (((time s)^3 : ℝ):ℂ) * physicalHeatSmoothedKernel (pos s hσ) (core hₐ s hσ hu T) x

private def powerAt (T : Operator) (x : UnitTorus × UnitTorus) :=
  (time s)^6 * ‖physicalHeatSmoothedKernel (pos s hσ) T x‖^2

private theorem scale (T : Operator) (x : UnitTorus × UnitTorus) :
    ‖entry hₐ s hσ hu T x‖^2 = powerAt s hσ (core hₐ s hσ hu T) x := by
  rw [entry,powerAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (time_pos s).le _),mul_pow,← pow_mul]

private theorem power_meas {μ : Measure Z} [IsFiniteMeasure μ] {T : Z → UnitTorusOperator}
    (hs : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun x : (UnitTorus × UnitTorus) × Z => powerAt s hσ (T x.2) x.1)
      ((ν₂).prod μ) := by
  let H := physicalHeatVector (L := 1) (pos s hσ)
  have hc : Continuous (fun x : (UnitTorus × UnitTorus) × UnitTorusOperator =>
      (time s)^6*‖⟪H x.1.1,x.2 (H x.1.2)⟫_ℂ‖^2) := by
    have hh : Continuous H := continuous_physicalHeatVector _
    exact continuous_const.mul ((((hh.comp continuous_fst.fst).inner
      (continuous_snd.clm_apply (hh.comp continuous_fst.snd))).norm).pow _)
  have hu : AEStronglyMeasurable (fun x : (UnitTorus × UnitTorus) × Z => x.1) ((ν₂).prod μ) :=
    measurable_fst.aestronglyMeasurable
  have hv : AEStronglyMeasurable (T ∘ Prod.snd) ((ν₂).prod μ) :=
    hs.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hp := hc.comp_aestronglyMeasurable (hu.prodMk hv)
  exact hp

private theorem point_energy {μ : Measure Z} [IsFiniteMeasure μ] {T : Z → UnitTorusOperator}
    (hs : AEStronglyMeasurable T μ) {D : ℝ}
    (he : ∀ᵐ x ∂ν₂, Integrable (fun z => powerAt s hσ (T z) x) μ ∧
      (∫ z, powerAt s hσ (T z) x ∂μ) ≤ D^2) :
    Integrable (fun z => (time s)^6 * Gauge.Shot.energy (pos s hσ) (T z)) μ ∧
      (∫ z, (time s)^6 * Gauge.Shot.energy (pos s hσ) (T z) ∂μ) ≤ D^2 := by
  let F (x : (UnitTorus × UnitTorus) × Z) := powerAt s hσ (T x.2) x.1
  have hm := power_meas s hσ hs
  have ho : Integrable F ((ν₂).prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨he.mono fun _ h => h.1,?_⟩
    refine (integrable_const (D^2)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans (le_of_eq ?_) hx.2
    exact integral_congr_ae (.of_forall fun z => Real.norm_of_nonneg
      (show 0 ≤ powerAt s hσ (T z) x from mul_nonneg (by positivity) (sq_nonneg _)))
  have hh (z : Z) : (time s)^6 * Gauge.Shot.energy (pos s hσ) (T z) =
      ∫ x, F (x,z) ∂ν₂ := by
    rw [Gauge.Shot.energy,← integral_const_mul]
    rfl
  simp_rw [hh]
  refine ⟨ho.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ ho,integral_prod _ ho]
  exact (integral_mono_ae ho.integral_prod_left (integrable_const (D^2))
    (he.mono fun _ h => h.2)).trans_eq (by simp)

theorem point_bound {μ : Measure Z} [IsProbabilityMeasure μ] {T : Z → Operator}
    {E : Set Z} (hE : MeasurableSet E) (hm : AEStronglyMeasurable T (μ.restrict E))
    {D : ℝ} (hd : 0 ≤ D) {p : ℕ} (hp : 2 ≤ p)
    (ht : ∀ᵐ x ∂ν₂, eLpNorm (fun z => entry hₐ s hσ hu (T z) x) p (μ.restrict E) ≤
      ENNReal.ofReal D) :
    let S := smoothing hₐ s hσ
    let V z := ‖S * T z * S‖
    IntegrableOn V E μ ∧ (∫ z in E, V z ∂μ) ≤ Real.exp (2*s) * D := by
  intro S V
  have hc : AEStronglyMeasurable (fun z => core hₐ s hσ hu (T z)) (μ.restrict E) := by
    exact (show Continuous (core hₐ s hσ hu) by unfold core; fun_prop).comp_aestronglyMeasurable hm
  obtain ⟨hi,hb⟩ := point_energy s hσ hc (D:=D) (by
    filter_upwards [ht] with x hx
    let f := fun z => entry hₐ s hσ hu (T z) x
    have hf : AEStronglyMeasurable f (μ.restrict E) := by
      exact (show Continuous (fun t => entry hₐ s hσ hu t x) by
        unfold entry core physicalHeatSmoothedKernel
        fun_prop).comp_aestronglyMeasurable hm
    have hs : Bound (μ.restrict E) p f D := ⟨hd,hf,hx⟩
    have hh := ((hs.indicator hE).limit hp).upper
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hE] at hh
    have hu' : Bound (μ.restrict E) 2 f D := ⟨hd,hf,hh⟩
    simp_rw [← scale hₐ s hσ hu]
    exact ⟨hu'.mem.integrable_norm_pow (by decide),hu'.moment (by decide)⟩)
  have he : AEStronglyMeasurable V (μ.restrict E) :=
    (show Continuous (fun A : Operator => ‖S * A * S‖) by fun_prop).comp_aestronglyMeasurable hm
  have hD : 0 ≤ Real.exp (2*s)*D := mul_nonneg (Real.exp_pos _).le hd
  let Y z := (time s)^6 * Gauge.Shot.energy (pos s hσ) (core hₐ s hσ hu (T z))
  have hr (z : Z) : ‖V z‖^2 ≤ Real.exp (2*s)^2 * Y z := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (domination hₐ s hσ hu (T z)).trans_eq ?_
    unfold Y
    rw [← mul_assoc,show Real.exp (2*s)^2*(time s)^6 = (time s)^4 by
      rw [time,← pow_mul,← pow_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring]
  have hi' := hi.const_mul (Real.exp (2*s)^2)
  have hw : Integrable (fun z => ‖V z‖^2) (μ.restrict E) :=
    hi'.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable he) (.of_forall fun z =>
      (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hr z))
  have hv : Bound (μ.restrict E) 2 V (Real.exp (2*s)*D) := by
    refine Bound.of_moment (by decide) hD he hw ((integral_mono hw hi' hr).trans ?_)
    rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have ha := (hv.indicator hE).mean (by decide)
  rw [integral_indicator hE,Real.norm_eq_abs] at ha
  exact ⟨hv.integral (by decide),(le_abs_self _).trans ha⟩

#print axioms point_bound
end PointKernel
end Critical.Shield.Prescribed

import FixedMass.ScreeningTranslate
import PAM4D.NoisePhysicalScaling
import PAM4D.TorusHeatMultiplier
import PAM4D.BoundedKernelHilbertSchmidt

/-! Compactly supported real profiles at physical scale w, periodized on the
unit torus and smoothed by heat at time γ w². The final normalization is
performed in the physical torus before translating to the testing center. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle (1:ℝ))))).map_eq

structure Pulse where
  p : Coordinates 4 → ℝ
  smooth : ContDiff ℝ ∞ p
  δ : ℝ
  radius : 0 ≤ δ
  support : ∀ x, δ < ‖x‖ → p x = 0
  nonzero : ∃ x, p x ≠ 0
  γ : ℝ
  time : 0 < γ

namespace Pulse
variable (v : Pulse)

theorem bounded : ∃ B : ℝ, ∀ x, |v.p x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Coordinates 4) v.δ).exists_bound_of_continuousOn
    v.smooth.continuous.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  rcases le_or_gt ‖x‖ v.δ with hx|hx
  · rw [← Real.norm_eq_abs]
    exact (hB _ (by simpa using hx)).trans (le_max_left _ _)
  · rw [v.support x hx,abs_zero]
    exact le_max_right _ _

/-- Dilation of a profile preserving its Euclidean L² norm. -/
def scaled (w : ℝ) (x : Coordinates 4) : ℝ := (w^2)⁻¹ * v.p (w⁻¹ • x)

theorem scaled_measurable (w : ℝ) : Measurable (v.scaled w) :=
  (v.smooth.continuous.measurable.comp (measurable_const_smul w⁻¹)).const_mul _

theorem scaled_support {w : ℝ} (hw : 0 < w) :
    ∀ x, w * v.δ < ‖x‖ → v.scaled w x = 0 := by
  intro x hx
  have hh : v.δ < ‖w⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),← div_eq_inv_mul]
    exact (lt_div_iff₀ hw).mpr (by rwa [mul_comm])
  rw [scaled,v.support _ hh,mul_zero]

theorem scaled_bounded (w : ℝ) :
    ∀ x, |v.scaled w x| ≤ (w^2)⁻¹ * v.bounded.choose := by
  intro x
  rw [scaled,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (w^2)⁻¹)]
  exact mul_le_mul_of_nonneg_left (v.bounded.choose_spec _) (by positivity)

theorem periodized_mem {w : ℝ} (hw : 0 < w) :
    MemLp (fun x : UnitTorus => (torusRealMollifier 1 (v.scaled w) x : ℂ)) 2 volume := by
  have hR := mul_nonneg hw.le v.radius
  have hm := torusRealMollifier_measurable le_rfl hR (v.scaled_measurable w) (v.scaled_support hw)
  refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    ((mollifierStencil 4 (w*v.δ)).card * ((w^2)⁻¹ * v.bounded.choose)) (.of_forall fun x => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact torusRealMollifier_abs_le le_rfl hR (v.scaled_support hw) (v.scaled_bounded w) x

def periodized {w : ℝ} (hw : 0 < w) : UnitTorusL2 := (v.periodized_mem hw).toLp _

theorem periodized_coe {w : ℝ} (hw : 0 < w) :
    ⇑(v.periodized hw) =ᵐ[volume] fun x => (torusRealMollifier 1 (v.scaled w) x : ℂ) :=
  (v.periodized_mem hw).coeFn_toLp

def raw (w : ℝ) : UnitTorusL2 :=
  if hw : 0 < w then
    torusFourierHeat (v.γ*w^2) (mul_nonneg v.time.le (sq_nonneg _)) (v.periodized hw)
  else 0

def normalized (w : ℝ) : UnitTorusL2 := ((‖v.raw w‖⁻¹ : ℝ) : ℂ) • v.raw w

def probe (w : ℝ) (y : UnitTorus) : UnitTorusL2 := torusTranslationIsometry y (v.normalized w)

theorem continuous (w : ℝ) : Continuous (v.probe w) :=
  continuous_unitTorusTranslation (v.normalized w)

theorem measurable (w : ℝ) : Measurable (v.probe w) := (v.continuous w).measurable

private theorem shift_preserving (y : UnitTorus) :
    MeasurePreserving (fun z : UnitTorus => z-y) volume volume := by
  simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
    (measurePreserving_add_right (volume : Measure UnitTorus) (-y))

theorem translate (w : ℝ) (x y : UnitTorus) :
    v.probe w (x+y) = torusTranslationIsometry y (v.probe w x) := by
  apply Lp.ext
  filter_upwards [torusTranslationIsometry_coe (x+y) (v.normalized w),
    torusTranslationIsometry_coe y (v.probe w x),
    (shift_preserving y).quasiMeasurePreserving.ae
      (torusTranslationIsometry_coe x (v.normalized w))] with z h₁ h₂ h₃
  change v.probe w (x+y) z = _ at h₁
  change v.probe w x (z-y) = _ at h₃
  rw [h₁,h₂,h₃,show z - (x+y) = z-y-x by abel]

theorem raw_real (w : ℝ) : ∀ᵐ x ∂volume, conj (v.raw w x) = v.raw w x := by
  rw [raw]
  split
  next hw =>
    have ht := mul_pos v.time (sq_pos_of_pos hw)
    rw [← torusHeatIntegralOperator_eq_fourier _ ht]
    filter_upwards [torusHeatIntegralOperator_coe _ ht (v.periodized hw)] with x hx
    rw [hx,boundedIntegralKernelFn,← integral_conj]
    apply integral_congr_ae
    filter_upwards [v.periodized_coe hw] with y hy
    simp only [hy,torusHeatKernel,map_mul,Complex.conj_ofReal]
  next =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx
    simp [hx]

theorem real (w : ℝ) (y : UnitTorus) : ∀ᵐ x ∂volume, (v.probe w y x).im = 0 := by
  let c : ℂ := ((‖v.raw w‖⁻¹ : ℝ) : ℂ)
  have he : ∀ᵐ x ∂volume, conj (v.normalized w x) = v.normalized w x := by
    filter_upwards [Lp.coeFn_smul c (v.raw w), v.raw_real w] with x hx hR
    change v.normalized w x = c * v.raw w x at hx
    rw [hx,map_mul,hR]
    simp [c]
  filter_upwards [torusTranslationIsometry_coe y (v.normalized w),
    (shift_preserving y).quasiMeasurePreserving.ae he] with x hx hr
  apply Complex.conj_eq_iff_im.mp
  rw [probe,hx,hr]

theorem norm_eq (w : ℝ) (y : UnitTorus) (h : v.raw w ≠ 0) : ‖v.probe w y‖ = 1 := by
  rw [probe,LinearIsometryEquiv.norm_map,normalized,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_le (w : ℝ) (y : UnitTorus) : ‖v.probe w y‖ ≤ 1 := by
  by_cases h : v.raw w = 0
  · simp [probe,normalized,h]
  · exact (v.norm_eq w y h).le

private theorem norm_sq_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) (g : X → ℝ) (hf : ⇑f =ᵐ[μ] g) : ‖f‖ ^ 2 = ∫ y, (g y) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  simp [hy,pow_two]

theorem periodized_norm_sq {w : ℝ} (hw : 0 < w) (h : w*v.δ < 1/2) :
    ‖v.periodized hw‖^2 = ∫ x, v.p x ^ 2 := by
  have hR := mul_nonneg hw.le v.radius
  have hm := v.scaled_measurable w
  have hs := v.scaled_support hw
  have hb := v.scaled_bounded w
  have hT := torusRealMollifier_measurable (L := 1) le_rfl hR hm hs
  have hB := torusRealMollifier_abs_le (L := 1) le_rfl hR hs hb
  have hE := congrArg (fun r : ℝ => r ^ 2)
    (periodicMollifierNoiseTest_norm_eq (L := 1) le_rfl hR hm hs hb h 0)
  dsimp only at hE
  rw [norm_sq_real _ _ (mollifierNoiseTest_coeFn hT hB 0),
    norm_sq_real _ _ (euclideanMollifierNoiseTest_coe hm hs hb 0)] at hE
  rw [integral_sub_left_eq_self (fun x => torusRealMollifier 1 (v.scaled w) x ^ 2) volume 0,
    integral_sub_left_eq_self (fun x => v.scaled w x ^ 2) volume 0] at hE
  rw [← complexL2_integral_norm_sq]
  calc
    _ = ∫ x, torusRealMollifier 1 (v.scaled w) x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [v.periodized_coe hw] with x hx
      rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    _ = ∫ x, v.scaled w x ^ 2 := hE
    _ = _ := by
      have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by
        simp [Coordinates,Module.finrank_pi]
      simp only [scaled,mul_pow,integral_const_mul]
      rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => v.p x ^ 2) hw.le,
        hdim,smul_eq_mul]
      field_simp
      ring

theorem mass_pos : 0 < ∫ x, v.p x ^ 2 := by
  have hc : HasCompactSupport (fun x => v.p x ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Coordinates 4) v.δ)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (by simp [v.support x h])
  obtain ⟨x,hx⟩ := v.nonzero
  exact (v.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hc
    (fun y => sq_nonneg _) (x := x) (pow_ne_zero _ hx)

theorem raw_nonzero {w : ℝ} (hw : 0 < w) (h : w*v.δ < 1/2) : v.raw w ≠ 0 := by
  intro he
  rw [raw,dif_pos hw] at he
  have h₀ : v.periodized hw = 0 := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hh := torusFourierHeat_repr (v.γ*w^2) (mul_nonneg v.time.le (sq_nonneg _))
      (v.periodized hw) k
    rw [he,map_zero] at hh
    rw [map_zero]
    exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.exp_ne_zero _)
  have hc := v.periodized_norm_sq hw h
  rw [h₀,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hc
  exact v.mass_pos.ne hc

theorem norm_one {w : ℝ} (hw : 0 < w) (h : w*v.δ < 1/2) (y : UnitTorus) :
    ‖v.probe w y‖ = 1 := v.norm_eq w y (v.raw_nonzero hw h)

theorem eventually_norm_one :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ y : UnitTorus, ‖v.probe w y‖ = 1 := by
  have hd : Tendsto (fun w : ℝ => w*v.δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.mul_const v.δ
  filter_upwards [self_mem_nhdsWithin,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
    with w hw h
  exact v.norm_one hw h

end Pulse
end Critical.Shield

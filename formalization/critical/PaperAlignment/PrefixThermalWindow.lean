import PaperAlignment.PrefixThermalRows
import PaperAlignment.PrefixThinKernel
import Critical.AlarmScaleWindow

/-! Output and velocity moments for a thermal window in the same normalization. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthWindowProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {n : ℕ} {V : Z → UnitTorusOperator} {x H K A b c N a z₁ : ℝ}

theorem row_moments_σ (hK : 0 ≤ K) (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) :
    ∀ᶠ N in atTop, ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {x : ℝ} {V : Z → UnitTorusOperator}, (∀ f, Measurable fun z => V z f) →
      OffBall.Source.RoughWindow μ V (short_time x) (Real.exp x) N (tiny N^255/2) z₁ a A →
      ∀ u, ∀ n : ℕ, 0 < n → n ≤ 8 →
      let Y (z) := OffBall.Source.row (short_time x) (Real.exp x) K (V z) u
      Integrable (fun z => Y z^n) μ ∧ (∫ z, Y z^n ∂μ) ≤ (tiny N^255)^n := by
  obtain ⟨C,hC,hh⟩ := OffBall.Source.window hK hz₁ ha hA
  have ht := tiny_zero.pow 255
  rw [zero_pow (by decide : (255:ℕ) ≠ 0)] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),tiny_margins (C*Real.sqrt 8),
    ht.eventually (ge_mem_nhds hz₁)] with N hN hcap hsmall
  intro Z _ μ _ x V hv h u n hn hh' Y
  have hp := tiny_pos hN
  obtain ⟨hi,hb⟩ := hh (short_time x) (Real.exp_pos _) hN (by positivity)
    (by linarith : tiny N^255/2 ≤ z₁) hv h u n hn
  refine ⟨hi,hb.trans (pow_le_pow_left₀ (by positivity) ?_ n)⟩
  have h₀ : C*Real.sqrt (n:ℝ)*tiny N ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hh')) hC.le) hp.le).trans hcap
  rw [div_eq_mul_inv (C*Real.sqrt (n:ℝ)),← tiny_sqrt hN,pow_succ _ 255]
  linarith only [mul_le_mul_of_nonneg_right h₀ (pow_nonneg hp.le 255)]

theorem window_slots_σ (hH : 0 ≤ H) (hb : 0 < b) (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {x : ℝ} {V : Z → UnitTorusOperator} {G : KineticMatrix} (hG : matrixCube G (1/8)),
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
      (∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f)) →
      (∀ f, Measurable fun z => V z f) →
      (∀ f, Measurable fun z => (V z * connector (matrixHeat G hG) x * V z) f) →
      (∀ z u v, |OffBall.Source.raw (short_time x) (V z) (u,v)| ≤
        H*(Real.exp x)⁻¹^6*OffBall.Source.edge b (Real.exp x) u v) →
      OffBall.Source.RoughWindow μ V (short_time x) (Real.exp x) N (tiny N^255/2) z₁ a A →
      ∀ n : ℕ, 0 < n → n ≤ 4 →
      SlotBound_σ μ V x n (tiny N^255) ∧
        SlotBound_σ μ (fun z => V z * connector (matrixHeat G hG) x * V z) x n
          (B*(tiny N^255)^2) := by
  obtain ⟨D,c,hD,hc,hl⟩ := thinLink_bound
  obtain ⟨B,hB,hT⟩ := OffBall.Source.triple_envelope hc hb hD hH
  have hk := mul_nonneg hH (OffBall.Source.loss_nonneg b)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),row_moments_σ hk hz₁ ha hA] with N hN hrow
  intro Z _ μ _ x V G hG hw hπ hs hr hm hd he h n hn hu
  have hp := tiny_pos hN
  let w := Real.exp x
  have hw' : 0 < w := Real.exp_pos _
  let Y (u : UnitTorus) (z : Z) := OffBall.Source.row (short_time x) w (H*OffBall.Source.loss b) (V z) u
  have hm' (u) : Measurable (Y u) :=
    measurable_const.min (measurable_physicalRoughKernelSupremum (short_time x) hw' V hm u)
  have hy (u z) : 0 ≤ Y u z := OffBall.Source.row_nonneg (short_time x) hw' hk (V z) u
  have hR := hrow hm h
  have h₁ (u v : UnitTorus) : 1 ≤ (1+dist u v/w)^16 :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  constructor
  · refine row_height_σ hk (by positivity) hn hm ?_ (fun u => hR u n hn (by omega))
    intro u v z
    have hh := (OffBall.Source.row_bound (short_time x) hw' hb hH (V z) (hs z) (he z) u v).1
    unfold windowSlot_σ
    rw [slot_raw_σ _ (hr z)]
    apply (le_div_iff₀' (by positivity : 0 < w^6)).mp
    exact hh.trans (mul_le_of_le_one_right (div_nonneg (hy u z) (by positivity))
      (inv_le_one_of_one_le₀ (h₁ u v)))
  · refine ⟨by positivity,slot_meas_σ hd x,?_⟩
    rintro ⟨u,v⟩
    obtain ⟨hi,hb'⟩ := hR u (2*n) (by omega) (by omega)
    obtain ⟨hj,hc'⟩ := hR v (2*n) (by omega) (by omega)
    have hprod := lp_product hn (by positivity : 0 ≤ tiny N^255)
      (hm' u) (hm' v) (hy u) (hy v) hi hj hb' hc'
    refine lp_of_scaled hB (by positivity) (fun z => mul_nonneg (hy u z) (hy v z)) ?_ hprod
    intro z
    have hh := hT hw' (short_time x) (hl hG x hw hπ) (V z) (hs z) (he z) u v
    unfold windowSlot_σ
    rw [slot_raw_σ _ (by intro f; simp only [ContinuousLinearMap.mul_apply,hr,connector_real]),
      thinLink_pair _ _ _ (hs z) (hr z)]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ w^6*(1+dist u v/w)^16)] at hh
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ w^6)
      (h₁ u v)) (abs_nonneg _)).trans hh

end Critical.Shield.Alarm.Mass.Force

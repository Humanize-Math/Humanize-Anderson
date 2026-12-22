import Critical.AnnulusFreeAdjustRow
import Critical.AnnulusFreeShortage

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlBalancedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlBalancedVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {N θ ℓ ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)
local notation "K" => UnitTorusOperator
variable
  {Y : S → Cell n → Ω → ℝ} {Z : Cell n → Ω → ℝ}


variable {r : Regions UnitTorus μ} {w B A : ℝ}

theorem Row.bill (h : Row r x w B Z) (i : Cell n) : Bill μ (Z i) B :=
  ⟨h.nn,h.centered.measured i,
    (ENNReal.le_ofReal_iff_toReal_le (h.centered.mem i).2.ne h.nn).mpr (h.centered.bound i)⟩

theorem Row.set_price (h : Row r x w B Z) (hn : 0 ≤ A) (ha : ∀ i, Bill μ (Z i) A) :
    Row r x w A Z := by
  refine ⟨hn,⟨h.centered.measured,h.centered.mean,h.centered.mem,?_⟩,h.local_meas⟩
  exact fun i => (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha i).bound).trans_eq
    (ENNReal.toReal_ofReal hn)

theorem Shortage.room_eighth {M : ℝ} (h : Shortage N θ M) :
    4*cellPrice N M ≤ allowance N θ/8 := by
  have ha : 1 ≤ cellPrice N M := one_le_pow₀ (by linarith only [abs_nonneg (M*Real.log N)] :
    1 ≤ 2*(|M*Real.log N|+1))
  have hb : 4*cellPrice N M ≤ localCap N θ := by
    linarith only [h.budget,mul_nonneg Turn.stop_nonneg (zero_le_one.trans ha)]
  have hk : 4 ≤ localCap N θ := by linarith only [hb,ha]
  nlinarith only [h.square,hb,hk,mul_le_mul_of_nonneg_right hk (zero_le_one.trans h.low)]

variable [IsProbabilityMeasure μ]

theorem balance_row (ht : ∀ t, Row r x w (B/8) (Y t))
    (hz : Row r x w (B/8) Z) (hp : 0 < (λ₀))
    (hj : ∀ i, Measurable (fun p : (S) × Ω => Y p.1 i p.2))
    (hl : ∀ i, Measurable[(inferInstance : MeasurableSpace (S)).prod
      (r.info (closedBall (tile x i) w))] (fun p : (S) × Ω => Y p.1 i p.2))
    (t : S) : Row r x w B (balance ℓ Y Z t) := by
  have hm (i : Cell n) : Bill μ (meanPatch ℓ Y i) (B/8) := by
    have he : meanPatch ℓ Y i = fun z => ∫ t in U, (λ₀)⁻¹ * Y t i z ∂π₀ := by
      funext z
      rw [integral_const_mul]
      rfl
    rw [he]
    refine average_scaled (Y:=fun t z => (λ₀)⁻¹ * Y t i z) (patch_meas _ _ _)
      (measurable_const.mul (hj i)) hz.nn ?_
    intro u _
    simp only [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    exact (ht u).bill i
  have hB : 0 ≤ B := by linarith only [hz.nn]
  have hb (i : Cell n) : Bill μ (balance ℓ Y Z t i) B := by
    refine (((((ht t).bill i).sub (hm i)).add (hz.bill i)).scale 2).mono ?_
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hB]
  refine ⟨hB,⟨fun i => (hb i).meas,?_,fun i => ⟨(hb i).meas.aestronglyMeasurable,
    (hb i).bound.trans_lt ENNReal.ofReal_lt_top⟩,fun i =>
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb i).bound).trans_eq
      (ENNReal.toReal_ofReal hB)⟩,?_⟩
  · intro i
    have hy (u) := ((ht u).centered.mem i).integrable (by norm_num)
    have hi : Integrable (Function.uncurry (fun u z => Y u i z))
        (((π₀).restrict (U)).prod μ) := by
      refine (integrable_prod_iff (hj i).aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hy,?_⟩
      refine (integrable_const (B/8)).mono'
        (hj i).norm.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using (bill_absolute ((ht u).bill i)).mean
    have hv : (∫ z, meanPatch ℓ Y i z ∂μ) = 0 := by
      have he := integral_integral_swap hi
      unfold meanPatch
      rw [integral_const_mul]
      rw [← he]
      simp only [fun u => (ht u).centered.mean i,integral_zero,mul_zero]
    have hm' : MemLp (meanPatch ℓ Y i) 128 μ :=
      ⟨(hm i).meas.aestronglyMeasurable,(hm i).bound.trans_lt ENNReal.ofReal_lt_top⟩
    have hav := hm'.integrable (by norm_num)
    unfold balance
    rw [integral_const_mul,integral_add (f:=fun z => Y t i z - meanPatch ℓ Y i z) ((hy t).sub hav)
        ((hz.centered.mem i).integrable (by norm_num)),integral_sub (hy t) hav,
      (ht t).centered.mean,hv,hz.centered.mean]
    ring
  intro i
  have hu : Measurable[r.info (closedBall (tile x i) w)] (meanPatch ℓ Y i) := by
    letI : MeasurableSpace Ω := r.info (closedBall (tile x i) w)
    exact measurable_const.mul (hl i).stronglyMeasurable.integral_prod_left.measurable
  exact measurable_const.mul ((((ht t).local_meas i).sub hu).add (hz.local_meas i))

end Critical.Tangent.FreeSum

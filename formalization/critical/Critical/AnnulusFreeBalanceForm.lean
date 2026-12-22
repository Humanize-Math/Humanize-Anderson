import Critical.AnnulusFreeBalanced
import Critical.AnnulusFreeFrame

noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass Classical
local instance whirlGradientBalanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlGradientBalanceVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g d₀ ℓ K : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
    {d : b.Ready r x N θ C R g a Z} {hm : 4*L ≤ n}
local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)


/-- Adjustment is made on the linear functional, before evaluating the displacement. -/
def meanForm (ℓ : ℝ) (Y : S → Cell n → Ω → E →L[ℝ] ℝ)
    (i : Cell n) (z : Ω) : E →L[ℝ] ℝ :=
  ((π₀).real (patch (1/(n:ℝ)) ℓ 0))⁻¹ • ∫ t in patch (1/(n:ℝ)) ℓ 0, Y t i z ∂π₀

def balanceForm (ℓ : ℝ) (Y : S → Cell n → Ω → E →L[ℝ] ℝ)
    (D : Cell n → Ω → E →L[ℝ] ℝ) (t : S) (i : Cell n) (z : Ω) : E →L[ℝ] ℝ :=
  (2:ℝ) • (Y t i z - meanForm ℓ Y i z + D i z)

variable {Y : S → Cell n → Ω → E →L[ℝ] ℝ} {D : Cell n → Ω → E →L[ℝ] ℝ}

omit m₀ [NeZero n] in
theorem meanForm_apply (hi : ∀ i z, IntegrableOn (fun t => Y t i z) (U) (π₀))
    (i : Cell n) (z : Ω) (u : E) :
    meanForm ℓ Y i z u = meanPatch ℓ (fun t j q => Y t j q u) i z := by
  rw [meanForm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.integral_apply (hi i z)]
  rfl

omit m₀ [NeZero n] in
theorem balanceForm_apply (hi : ∀ i z, IntegrableOn (fun t => Y t i z) (U) (π₀))
    (V : Ω → E) (t : S) (i : Cell n) (z : Ω) :
    balanceForm ℓ Y D t i z (V z) =
      balance ℓ (fun u j q => Y u j q (V q)) (fun j q => D j q (V q)) t i z := by
  rw [balanceForm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,meanForm_apply hi]
  rfl

omit m₀ [NeZero n] in
theorem balanceForm_estimate (hp : 0 < (λ₀)) (hy : ∀ t i z, ‖Y t i z‖ ≤ K/8)
    (hd : ∀ i z, ‖D i z‖ ≤ K/8) (t : S) (i : Cell n) (z : Ω) :
    ‖balanceForm ℓ Y D t i z‖ ≤ K := by
  have he : ‖meanForm ℓ Y i z‖ ≤ K/8 := by
    rw [meanForm]
    refine (norm_smul_le (λ₀)⁻¹ (∫ t in U, Y t i z ∂π₀)).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const (C:=K/8)
      (measure_lt_top (π₀) (U)) (fun q _ => hy q i z)) (inv_nonneg.mpr hp.le)).trans ?_
    rw [mul_comm (K/8),← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  rw [balanceForm]
  refine (norm_smul_le (2:ℝ) (Y t i z - meanForm ℓ Y i z + D i z)).trans ?_
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hn := (norm_nonneg _).trans (hd i z)
  linarith only [norm_add_le (Y t i z - meanForm ℓ Y i z) (D i z),
    norm_sub_le (Y t i z) (meanForm ℓ Y i z),hy t i z,hd i z,he,hn]

omit [NeZero n] in
theorem balanceForm_strong {i : Cell n} (hy : StronglyMeasurable (fun p : (S) × Ω => Y p.1 i p.2))
    (hd : StronglyMeasurable (D i)) (t : S) :
    StronglyMeasurable (balanceForm ℓ Y D t i) := by
  have ha : StronglyMeasurable (Y t i) :=
    hy.comp_measurable (measurable_const.prodMk measurable_id)
  have hb : StronglyMeasurable (fun z => ∫ t in U, Y t i z ∂π₀) :=
    hy.integral_prod_left
  have he : StronglyMeasurable (meanForm ℓ Y i) := hb.const_smul (λ₀)⁻¹
  exact ((ha.sub he).add hd).const_smul (2:ℝ)

def Base.inflate (d₀ : b.Base r x N θ C g (K/8) a) (hk : 0 ≤ K) :
    b.Base r x N θ C g K a :=
  ⟨d₀.re,d₀.size,d₀.close,d₀.positive,fun i => (d₀.derivative i).mono fun _ hz =>
    hz.trans (mul_le_mul_of_nonneg_right (by linarith only [hk]) d₀.positive.le),
    d₀.gd,d₀.gc,d₀.ld,d₀.lc⟩

omit [IsProbabilityMeasure μ] [NeZero n] in
theorem approx_action [SFinite μ] {V : Ω → E} {F : Ω → UnitTorusOperator} {ε : ℝ}
    {v : View n N θ} (hp : 0 < (λ₀))
    (hi : ∀ i z, IntegrableOn (fun t => Y t i z) (U) (π₀))
    (ha : ApproxSlices μ v x ℓ ε F (fun t i z => Y t i z (V z)) (fun i z => D i z (V z))) :
    Slices μ v x ℓ ε F (fun t i z => ((λ₀)⁻¹ * (1/2)) * balanceForm ℓ Y D t i z (V z))
      (fun i z => D i z (V z)) := by
  have hz (i : Cell n) : Measurable (fun z => D i z (V z)) := by
    have hm : Measurable (fun z => v.cellMean ℓ x (F z) i) :=
      (ha.measured i).stronglyMeasurable.integral_prod_left.measurable
    simpa only [sub_sub_cancel] using hm.sub (ha.cell i).meas
  simpa only [balanceForm_apply hi V,mul_assoc] using ha.install hp hz

end Critical.Tangent.FreeSum.Response

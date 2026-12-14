import FixedMass.PhysicalCutoffIncrement
import FixedMass.PhysicalHeatConnector

/-! Weighted estimates for the actual heat mixture in the finite cutoff
increment used between successive screening changes in v9, §3.2. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def cutoffIncrementInterval (a b α : ℝ) : Set ℝ :=
  Ioc (a - α * (a + b)) (b - α * (a + b))

def cutoffIncrementHeat (m a b α t : ℝ) (x : UnitTorus) : ℝ :=
  Real.exp (-m * (t + α * (a + b))) * compactTorusHeat4 1 t x

theorem measurable_cutoffIncrementHeat (m a b α : ℝ) :
    Measurable (fun z : ℝ × UnitTorus ↦ cutoffIncrementHeat m a b α z.1 z.2) :=
  (Real.continuous_exp.measurable.comp ((measurable_fst.add_const _).const_mul _)).mul
    (compactTorusHeat4_joint_measurable 1)

def cutoffIncrementHeatKernel (m a b α : ℝ) (x : UnitTorus) : ℝ :=
  ∫ t in cutoffIncrementInterval a b α, cutoffIncrementHeat m a b α t x

theorem measurable_cutoffIncrementHeatKernel (m a b α : ℝ) :
    Measurable (cutoffIncrementHeatKernel m a b α) :=
  ((measurable_cutoffIncrementHeat m a b α).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

private theorem mem_cutoffIncrementInterval_bounds {r b α t : ℝ} (hr : 0 < r)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 10) (hb : r ^ 2 ≤ b) (hb₁ : b ≤ 4 * r ^ 2)
    (ht : t ∈ cutoffIncrementInterval (r ^ 2) b α) :
    r ^ 2 / 2 ≤ t ∧ t ≤ 4 * r ^ 2 := by
  have hShift : 0 ≤ α * (r ^ 2 + b) := mul_nonneg hα (by linarith only [sq_nonneg r, hb])
  have hUpper : α * (r ^ 2 + b) ≤ r ^ 2 / 2 := calc
    _ ≤ α * (5 * r ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hb₁]) hα
    _ ≤ (1 / 10) * (5 * r ^ 2) := mul_le_mul_of_nonneg_right hα₁ (by positivity)
    _ = _ := by ring
  have ht₀ := ht.1
  have ht₁ := ht.2
  exact ⟨by linarith only [hUpper,ht₀], by linarith only [hShift,hb₁,ht₁]⟩

private theorem cutoffIncrementHeat_nonneg (m a b α t : ℝ) (x : UnitTorus) :
    0 ≤ cutoffIncrementHeat m a b α t x :=
  mul_nonneg (Real.exp_nonneg _) (periodHeat4Real_nonneg _ _ _)

private theorem cutoffIncrementMeasure_univ (a b α : ℝ) :
    (volume.restrict (cutoffIncrementInterval a b α)) univ = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply_univ, cutoffIncrementInterval, Real.volume_Ioc]
  congr 1
  ring

private theorem heat_mixture_bounds {F : UnitTorus → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (hF₀ : ∀ x t, 0 ≤ F x t)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {w : UnitTorus → ℝ≥0∞} (hw : Measurable w)
    {M S : ℝ}
    (hPoint : ∀ᵐ t ∂ν, ∀ x, F x t ≤ M)
    (hWeight : ∀ᵐ t ∂ν, (∫⁻ x, w x * ENNReal.ofReal (F x t)) ≤ ENNReal.ofReal S) :
    (∀ x, 0 ≤ (∫ t, F x t ∂ν) ∧ (∫ t, F x t ∂ν) ≤ M * ν.real univ) ∧
    (∫⁻ x, w x * ENNReal.ofReal (∫ t, F x t ∂ν)) ≤ ENNReal.ofReal S * ν univ := by
  have hSection (x : UnitTorus) : Measurable (F x) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hB (x : UnitTorus) : ∀ᵐ t ∂ν, ‖F x t‖ ≤ M := hPoint.mono fun t ht ↦ by
    rw [Real.norm_of_nonneg (hF₀ x t)]
    exact ht x
  have hIntegrable (x : UnitTorus) : Integrable (F x) ν :=
    (integrable_const M).mono' (hSection x).aestronglyMeasurable (hB x)
  constructor
  · intro x
    have h₀ : 0 ≤ ∫ t, F x t ∂ν := integral_nonneg (hF₀ x)
    have hM : ‖∫ t, F x t ∂ν‖ ≤ M * ν.real univ := norm_integral_le_of_norm_le_const (hB x)
    rw [Real.norm_of_nonneg h₀] at hM
    exact ⟨h₀,hM⟩
  · have hEq (x : UnitTorus) : w x * ENNReal.ofReal (∫ t, F x t ∂ν) =
        ∫⁻ t, w x * ENNReal.ofReal (F x t) ∂ν := by
      rw [lintegral_const_mul _ (hSection x).ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal (hIntegrable x) (.of_forall (hF₀ x))]
    have hJoint : Measurable (fun q : UnitTorus × ℝ ↦ w q.1 * ENNReal.ofReal (F q.1 q.2)) :=
      (hw.comp measurable_fst).mul hF.ennreal_ofReal
    simp_rw [hEq]
    rw [lintegral_lintegral_swap hJoint.aemeasurable]
    exact (lintegral_mono_ae hWeight).trans_eq (lintegral_const _)

private theorem cutoffIncrementHeat_le_heat {m a b α t : ℝ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (ht : t ∈ cutoffIncrementInterval a b α) (x : UnitTorus) :
    cutoffIncrementHeat m a b α t x ≤ compactTorusHeat4 1 t x := by
  have h : a - α * (a + b) < t := ht.1
  unfold cutoffIncrementHeat
  refine mul_le_of_le_one_left (periodHeat4Real_nonneg _ _ _) (Real.exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) (by linarith only [h,ha])

private theorem compactHeat_le_of_window {A r t : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ht : r^2/2 ≤ t)
    (hHeat : ∀ x : UnitTorus, compactTorusHeat4 1 t x ≤ A*(t⁻¹^2+1)) (x : UnitTorus) :
    compactTorusHeat4 1 t x ≤ 5*A*r⁻¹^4 := by
  have ht₀ := (half_pos (sq_pos_of_pos hr)).trans_le ht
  have hInv : t⁻¹ ≤ 2 * r⁻¹^2 := by
    refine ((inv_le_inv₀ ht₀ (half_pos (sq_pos_of_pos hr))).2 ht).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_pow, mul_comm]
  have hSq : t⁻¹^2 ≤ 4*r⁻¹^4 := (pow_le_pow_left₀ (inv_nonneg.mpr ht₀.le) hInv 2).trans_eq (by ring)
  have hOne : 1 ≤ r⁻¹^4 := one_le_pow₀ (by simpa only [one_div] using (one_le_div hr).2 hr₁)
  refine (hHeat x).trans ?_
  rw [show 5*A*r⁻¹^4 = A*(5*r⁻¹^4) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hSq,hOne]) hA

private theorem compactHeat_weight_le_of_window {B r t : ℝ} (p : ℕ) (hB : 0 ≤ B)
    (hr : 0 < r) (ht₁ : t ≤ 4*r^2)
    (hWeight : (∫⁻ x : Coordinates 4, periodHeatWeight 1 r p x * periodHeat4 1 t x ∂periodMeasure4 1) ≤
      ENNReal.ofReal (B * (1 + Real.sqrt t / r)^p)) :
    (∫⁻ x : UnitTorus, compactTorusHeatWeight 1 r p x * ENNReal.ofReal (compactTorusHeat4 1 t x)) ≤
      ENNReal.ofReal (B*3^p) := by
  have hInt : (∫⁻ x : UnitTorus, compactTorusHeatWeight 1 r p x * ENNReal.ofReal (compactTorusHeat4 1 t x)) ≤
      ENNReal.ofReal (B * (1 + Real.sqrt t / r)^p) := by
    rw [← (torusProjection4_measurePreserving 1).lintegral_comp
      ((compactTorusHeatWeight_measurable 1 r p).mul (compactTorusHeat4_measurable 1 t).ennreal_ofReal)]
    simp only [compactTorusHeatWeight_projection,compactTorusHeat4_projection,periodHeat4Real]
    exact (lintegral_mono fun x ↦ mul_le_mul_left' ENNReal.ofReal_toReal_le _).trans hWeight
  have hSqrt : Real.sqrt t ≤ 2*r := (Real.sqrt_le_sqrt ht₁).trans_eq (by
    rw [show (4 : ℝ)*r^2 = (2*r)^2 by ring,Real.sqrt_sq (by positivity)])
  have hRatio : Real.sqrt t / r ≤ 2 := (div_le_iff₀ hr).2 hSqrt
  refine hInt.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hRatio]) _) hB

set_option maxHeartbeats 850000 in
theorem exists_cutoffIncrementHeatKernel_bounds (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r b α : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 → 0 ≤ α → α ≤ 1 / 10 →
      r ^ 2 ≤ b → b ≤ 4 * r ^ 2 →
      (∀ x, 0 ≤ cutoffIncrementHeatKernel m (r ^ 2) b α x ∧
        cutoffIncrementHeatKernel m (r ^ 2) b α x ≤ C * (b-r^2) * r⁻¹^4) ∧
      (∫⁻ x, compactTorusHeatWeight 1 r p x * ENNReal.ofReal (cutoffIncrementHeatKernel m (r ^ 2) b α x)) ≤
        ENNReal.ofReal (C * (b-r^2)) := by
  obtain ⟨A,hA,hHeat⟩ := periodHeat4Real_uniform
  obtain ⟨B,hB,hWeight⟩ := periodHeat4_weight_moment p
  let C := 5 * A + B * 3^p
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro m r b α hm hr hr₁ hα hα₁ hb hb₁
  let a := r^2
  let I := cutoffIncrementInterval a b α
  let ν := (volume : Measure ℝ).restrict I
  have hMeasure : ν univ = ENNReal.ofReal (b-a) := cutoffIncrementMeasure_univ a b α
  have hVol : ν.real univ = b-a := by rw [Measure.real_def,hMeasure,ENNReal.toReal_ofReal (sub_nonneg.mpr hb)]
  letI : IsFiniteMeasure ν := ⟨by rw [hMeasure]; exact ENNReal.ofReal_lt_top⟩
  have hInterval : MeasurableSet I := measurableSet_Ioc
  have hTime : ∀ᵐ t ∂ν, t ∈ I := ae_restrict_mem (μ := (volume : Measure ℝ)) hInterval
  let F (x : UnitTorus) (t : ℝ) := cutoffIncrementHeat m a b α t x
  have hSwap : Measurable (fun z : UnitTorus × ℝ ↦ (z.2,z.1)) := measurable_snd.prodMk measurable_fst
  have hF : Measurable (Function.uncurry F) := by
    change Measurable ((fun z : ℝ × UnitTorus ↦ cutoffIncrementHeat m a b α z.1 z.2) ∘
      (fun z : UnitTorus × ℝ ↦ (z.2,z.1)))
    exact (measurable_cutoffIncrementHeat m a b α).comp hSwap
  have hF₀ (x : UnitTorus) (t : ℝ) : 0 ≤ F x t := cutoffIncrementHeat_nonneg m a b α t x
  have hSup : ∀ᵐ t ∂ν, ∀ x, F x t ≤ 5*A*r⁻¹^4 := hTime.mono fun t ht x ↦ by
    have htLow := (mem_cutoffIncrementInterval_bounds hr hα hα₁ hb hb₁ ht).1
    have ht₀ := (half_pos (sq_pos_of_pos hr)).trans_le htLow
    refine (cutoffIncrementHeat_le_heat hm (sq_nonneg r) ht x).trans
      (compactHeat_le_of_window hA hr hr₁ htLow (fun y ↦ ?_) x)
    simpa only [compactTorusHeat4, inv_one, one_pow] using hHeat zero_lt_one ht₀ (torusRepresentative4 1 y)
  let w := compactTorusHeatWeight 1 r p
  have hW : ∀ᵐ t ∂ν, (∫⁻ x, w x * ENNReal.ofReal (F x t)) ≤ ENNReal.ofReal (B*3^p) := hTime.mono fun t ht ↦ by
    obtain ⟨htLow,htHigh⟩ := mem_cutoffIncrementInterval_bounds hr hα hα₁ hb hb₁ ht
    have ht₀ := (half_pos (sq_pos_of_pos hr)).trans_le htLow
    refine (lintegral_mono fun x ↦ mul_le_mul_left'
      (ENNReal.ofReal_le_ofReal (cutoffIncrementHeat_le_heat hm (sq_nonneg r) ht x)) _).trans ?_
    exact compactHeat_weight_le_of_window p hB hr htHigh (hWeight zero_lt_one hr ht₀)
  obtain ⟨hPoint,hWeighted⟩ := heat_mixture_bounds hF hF₀ ν (compactTorusHeatWeight_measurable 1 r p)
    hSup hW
  constructor
  · intro x
    refine ⟨(hPoint x).1,(hPoint x).2.trans ?_⟩
    rw [hVol, show 5*A*r⁻¹^4*(b-a) = (5*A)*(b-a)*r⁻¹^4 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ B*3^p)) (sub_nonneg.mpr hb)) (by positivity)
  · refine hWeighted.trans ?_
    rw [hMeasure,← ENNReal.ofReal_mul (show 0 ≤ B*3^p by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 5*A)) (sub_nonneg.mpr hb))

set_option maxHeartbeats 1300000 in
theorem cutoffIncrementHeatKernel_fourier {m r b α : ℝ} (hm : 0 < m) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 10) (hb : r ^ 2 ≤ b) (hb₁ : b ≤ 4 * r ^ 2) (k : Grid 4) :
    (∫ x, (cutoffIncrementHeatKernel m (r ^ 2) b α x : ℂ) * compactTorusCharacter 1 k x) =
      (cutoffResidualSymbol m (r ^ 2) b α k : ℂ) := by
  obtain ⟨A,hA,hHeat⟩ := periodHeat4Real_uniform
  let a := r^2
  let d := α*(a+b)
  let I := cutoffIncrementInterval a b α
  let ν := (volume : Measure ℝ).restrict I
  let μ : Measure UnitTorus := volume
  let F (t : ℝ) (x : UnitTorus) := cutoffIncrementHeat m a b α t x
  let χ := compactTorusCharacter 1 k
  let G (q : ℝ × UnitTorus) : ℂ := (F q.1 q.2 : ℂ) * χ q.2
  have hI : MeasurableSet I := measurableSet_Ioc
  have hTime : ∀ᵐ t ∂ν, t ∈ I := ae_restrict_mem (μ := (volume : Measure ℝ)) hI
  have hMeasure : ν univ = ENNReal.ofReal (b-a) := cutoffIncrementMeasure_univ a b α
  letI : IsFiniteMeasure ν := ⟨by rw [hMeasure]; exact ENNReal.ofReal_lt_top⟩
  have hG : Measurable G :=
    (Complex.continuous_ofReal.measurable.comp (measurable_cutoffIncrementHeat m a b α)).mul
      ((compactTorusCharacter_measurable 1 k).comp measurable_snd)
  have hInt : Integrable G (ν.prod μ) := by
    refine (integrable_const (5*A*r⁻¹^4)).mono' hG.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae hTime] with q hq
    have hq' : q.1 ∈ I := hq
    have htLow := (mem_cutoffIncrementInterval_bounds hr hα hα₁ hb hb₁ hq').1
    have ht₀ := (half_pos (sq_pos_of_pos hr)).trans_le htLow
    change ‖(F q.1 q.2 : ℂ) * χ q.2‖ ≤ _
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (cutoffIncrementHeat_nonneg m a b α q.1 q.2),
      compactTorusCharacter_norm, mul_one]
    refine (cutoffIncrementHeat_le_heat hm.le (sq_nonneg r) hq' q.2).trans
      (compactHeat_le_of_window hA hr hr₁ htLow (fun y ↦ ?_) q.2)
    simpa only [compactTorusHeat4, inv_one, one_pow] using hHeat zero_lt_one ht₀ (torusRepresentative4 1 y)
  have hFourier (t : ℝ) (ht : t ∈ I) : (∫ x, G (t,x) ∂μ) =
      (Real.exp (-m*d) * freeHeatSymbol t (massiveFrequency m k) : ℝ) := by
    have ht₀ := (half_pos (sq_pos_of_pos hr)).trans_le (mem_cutoffIncrementInterval_bounds hr hα hα₁ hb hb₁ ht).1
    change (∫ x, (F t x : ℂ) * χ x) = _
    simp only [F,cutoffIncrementHeat,Complex.ofReal_mul,mul_assoc]
    rw [integral_const_mul, compactTorusHeat4_fourierMultiplier 1 ht₀,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [freeHeatSymbol, ← Real.exp_add, massiveFrequency]
    congr 1
    dsimp only [d]
    ring
  calc
    _ = ∫ x, ∫ t, G (t,x) ∂ν ∂μ := by
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        change ((∫ t, F t x ∂ν : ℝ) : ℂ) * χ x = _
        rw [← integral_complex_ofReal, ← integral_mul_const]
    _ = ∫ t, ∫ x, G (t,x) ∂μ ∂ν := (integral_integral_swap hInt).symm
    _ = ∫ t, ((Real.exp (-m*d) * freeHeatSymbol t (massiveFrequency m k) : ℝ) : ℂ) ∂ν :=
      integral_congr_ae (hTime.mono hFourier)
    _ = _ := by
      have hEnds : a-d ≤ b-d := sub_le_sub_right hb d
      rw [integral_complex_ofReal, integral_const_mul]
      change ((Real.exp (-m*d) * (∫ t in Ioc (a-d) (b-d), freeHeatSymbol t (massiveFrequency m k)) : ℝ) : ℂ) = _
      rw [← intervalIntegral.integral_of_le hEnds]
      have hC : Continuous (fun t ↦ freeHeatSymbol t (massiveFrequency m k)) :=
        Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun _ _ ↦ hasDerivAt_cutoffGreenSymbol (massiveFrequency_pos hm k)) (hC.intervalIntegrable _ _)]
      rfl

end FixedMass

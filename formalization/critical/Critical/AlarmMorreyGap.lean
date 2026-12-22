import Critical.AlarmMorreyStep
import Critical.LayerRun

/-! A partially screened gap at time 2(Rr)² gives the bare quadratic
form a strictly positive lower bound on every test at radius r. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory Modes Set Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem compare (a : RealAxis.HeatSymbol) {s : ℝ} (hs : 0 < s) (u : UnitTorusL2) :
    (⟪Screen.corr a (2*s) u,u⟫_ℂ).re ≤
      (⟪u,freeCorrection 1 s zero_lt_one hs u⟫_ℂ).re := by
  rw [← Screen.corr_iso hs,← inner_conj_symm u (Screen.corr Screen.iso s u),Complex.conj_re]
  have ht : 0 < 2*s := by positivity
  refine hasSum_le (fun k => ?_) (Screen.corr_sum a ht u) (Screen.corr_sum Screen.iso hs u)
  have h := Screen.corr_rescale ht (massiveFrequency_pos zero_lt_one k)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (show (1:ℝ)/2*massiveFrequency 1 k ≤ a.ω k by linarith only [a.lower k])
  rw [show 2*s*(1/2) = s by ring] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

private theorem local_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ {r δ : ℝ}, 0 < r → r ≤ 1 →
    2*Real.pi*r ≤ 1 → ∀ {E : Set UnitTorus}, MeasurableSet E →
    B / r^6 * (volume : Measure UnitTorus).real E ≤ δ * r⁻¹^2 / 2 →
    ∀ (a : RealAxis.HeatSymbol) (u : UnitTorusDomain),
      (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → (u:UnitTorusL2) x = 0) →
      (⟪Screen.corr a (2*r^2) u,(u:UnitTorusL2)⟫_ℂ).re ≤ δ*r⁻¹^2/2*‖(u:UnitTorusL2)‖^2 := by
  have hm := (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨B,hB,hPoint⟩ := exists_freeCorrectionKernel_pointwise_bounds hm
  refine ⟨B,hB,?_⟩
  intro r δ hr hr₁ hStep E hE hVol a u hu
  let τ := r ^ 2
  let hτ : 0 < τ := sq_pos_of_pos hr
  let L := freeCorrection 1 τ hm hτ
  let K := freeCorrectionKernel 1 τ
  let v : UnitTorusL2 := u
  have hK (z : UnitTorus × UnitTorus) : ‖K z‖ ≤ B / r ^ 6 := by
    rw [show K z = K (z.1 - z.2, 0) from freeCorrectionKernel_sub 1 τ z.1 z.2]
    exact (hPoint hr hr₁ hStep (z.1 - z.2)).1
  have hEq : L = boundedIntegralKernelOperator (measurable_freeCorrectionKernel hm hτ)
      (div_nonneg hB (pow_nonneg hr.le _)) hK := by
    change freeCorrection 1 τ hm hτ = _
    rw [freeCorrection_eq_integralKernel hm hτ]
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (boundedIntegralKernelOperator_coe _ _ _ f).trans (boundedIntegralKernelOperator_coe _ _ _ f).symm
  have hL : (⟪v,L v⟫_ℂ).re ≤ δ * r⁻¹ ^ 2 / 2 * ‖v‖ ^ 2 := by
    rw [hEq]
    exact (Complex.re_le_norm _).trans ((norm_inner_kernel_le_of_supported
      (measurable_freeCorrectionKernel hm hτ) (div_nonneg hB (pow_nonneg hr.le _)) hK hE v hu).trans
      (mul_le_mul_of_nonneg_right hVol (sq_nonneg _)))
  exact (compare a hτ v).trans hL

theorem local_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ {A : DomainOp} {a : RealAxis.HeatSymbol} {r : ℝ},
      0 < r → R*r ≤ 1 → 2*Real.pi*(R*r) ≤ 1 →
      Screen.Lower a (Screen.form A) (2*(R*r)^2) (2*δ) → LocalGap A r c := by
  obtain ⟨B,hB,hMain⟩ := local_bound
  let R := 1 + 32 * B / δ
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (by positivity) hδ.le)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let c := δ * R⁻¹ ^ 2 / 2
  refine ⟨R,c,hR₀,by dsimp [c]; positivity,?_⟩
  intro A a r hr hRr hSmall hGap z u hu
  let E := unitGaugeCube z r 4
  have hSub : E ⊆ Metric.closedBall z r := by
    have h := unitGaugeCube_subset_closedBall z hr (show (0 : ℝ) ≤ 4 by norm_num)
    have hS : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [hS,
      mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hVol : (volume : Measure UnitTorus).real E ≤ (2 * r) ^ 4 := by
    have h := (measure_mono hSub).trans (unitTorus_volume_closedBall_le z hr.le)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * r) ^ 4)] using h'
  have hRpow : R ≤ R ^ 4 := le_self_pow₀ hR (by decide : (4 : ℕ) ≠ 0)
  have hCoeff : 16 * B ≤ δ * R ^ 4 / 2 := by
    have h : 32 * B / δ ≤ R ^ 4 := (le_add_of_nonneg_left zero_le_one).trans hRpow
    have h' := (div_le_iff₀ hδ).mp h
    rw [mul_comm (R ^ 4) δ] at h'
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rwa [show 16 * B * 2 = 32 * B by ring]
  have hVol' : B / (R * r) ^ 6 * (volume : Measure UnitTorus).real E ≤ δ * (R * r)⁻¹ ^ 2 / 2 := by
    refine (mul_le_mul_of_nonneg_left hVol (by positivity)).trans ?_
    have hRr₀ : 0 < R * r := mul_pos hR₀ hr
    calc
      _ = (16 * B) * r ^ 4 / (R * r) ^ 6 := by ring
      _ ≤ (δ * R ^ 4 / 2) * r ^ 4 / (R * r) ^ 6 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCoeff (pow_nonneg hr.le _)) (pow_nonneg hRr₀.le _)
      _ = _ := by field_simp [hR₀.ne', hr.ne']; ring
  have h := hMain (mul_pos hR₀ hr) hRr hSmall (measurableSet_unitGaugeCube z r 4)
    hVol' a u hu
  have hScale : c * r⁻¹ ^ 2 = δ * (R * r)⁻¹ ^ 2 / 2 := by
    rw [mul_inv_rev, mul_pow]
    dsimp only [c]
    ring
  have hd := hGap u
  rw [Screen.level,Screen.form,Screen.mass,
    show 2*δ/(2*(R*r)^2) = δ*(R*r)⁻¹^2 by rw [inv_pow]; ring] at hd
  rw [hScale,← inner_conj_symm,Complex.conj_re]
  linarith only [h,hd]

end Critical.Shield.Alarm.Morrey


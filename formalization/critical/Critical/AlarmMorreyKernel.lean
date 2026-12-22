import Critical.MaskMoments
import FixedMass.ScreeningWeightedInverse
import FixedMass.ScreeningCutoffLipschitz

/-! A localized commutator estimate for all preceding insertion kernels at once.
The only kernel inputs are the two (a.e.) second moment bounds. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 680000

private theorem inner_cutoff (ψ : C(UnitTorus, ℂ)) (hr : ∀ x, conj (ψ x) = ψ x)
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖K z‖ ≤ B) (u : UnitTorusL2) :
    let L : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
    let M := torusMultiplication ψ
    ⟪u, kernelDoubleCommutator L M u⟫_ℂ =
      ∫ z : UnitTorus × UnitTorus, conj (u z.1) * K z * u z.2 * (ψ z.1 - ψ z.2)^2
        ∂((volume : Measure UnitTorus).prod volume) := by
  intro L M
  let w := M u
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let W (v q : UnitTorusL2) (z : UnitTorus × UnitTorus) := conj (v z.1) * K z * q z.2
  have hInt (v q : UnitTorusL2) : Integrable (W v q) μ := complexTorusKernelPair_integrable hK hB v q
  have hPair (v q : UnitTorusL2) : ⟪v, L q⟫_ℂ = ∫ z, W v q z ∂μ :=
    boundedIntegralKernelOperator_inner hK hB₀ hB q v
  have hM : ∀ v q : UnitTorusL2, ⟪v, M q⟫_ℂ = ⟪M v, q⟫_ℂ :=
    torusMultiplication_symmetric ψ hr
  simp only [kernelDoubleCommutator, inner_add_right, inner_sub_right, hM, hPair]
  have hSum : (∫ z, (W u (M w) - (W w w + W w w) + W (M w) u) z ∂μ) =
      (∫ z, W u (M w) z ∂μ) - ((∫ z, W w w z ∂μ) + (∫ z, W w w z ∂μ)) +
        (∫ z, W (M w) u z ∂μ) := by
    have hMid : (∫ z, (W w w + W w w) z ∂μ) = (∫ z, W w w z ∂μ) + ∫ z, W w w z ∂μ :=
      integral_add (hInt w w) (hInt w w)
    calc
      _ = (∫ z, (W u (M w) - (W w w + W w w)) z ∂μ) + ∫ z, W (M w) u z ∂μ :=
        integral_add ((hInt u (M w)).sub ((hInt w w).add (hInt w w))) (hInt (M w) u)
      _ = (∫ z, W u (M w) z ∂μ) - (∫ z, (W w w + W w w) z ∂μ) + ∫ z, W (M w) u z ∂μ :=
        congrArg (· + (∫ z, W (M w) u z ∂μ)) (integral_sub (hInt u (M w)) ((hInt w w).add (hInt w w)))
      _ = _ := by rw [hMid]
  rw [← hSum]
  apply integral_congr_ae
  have hPoint (v : UnitTorusL2) : ⇑(M v) =ᵐ[(volume : Measure UnitTorus)]
      fun x ↦ ψ x * v x := torusMultiplication_coe _ v
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hPoint u),
    Measure.quasiMeasurePreserving_snd.ae (hPoint u),
    Measure.quasiMeasurePreserving_fst.ae (hPoint w),
    Measure.quasiMeasurePreserving_snd.ae (hPoint w)] with z h₁ h₂ h₃ h₄
  change w z.1 = ψ z.1 * u z.1 at h₁
  change w z.2 = ψ z.2 * u z.2 at h₂
  change M w z.1 = ψ z.1 * w z.1 at h₃
  change M w z.2 = ψ z.2 * w z.2 at h₄
  change W u (M w) z - (W w w z + W w w z) + W (M w) u z = _
  simp only [W, h₃, h₄, h₁, h₂, map_mul, hr]
  ring

private theorem commutator {E J : ℝ} (k : Moments E)
    (ψ : C(UnitTorus, ℂ)) (hr : ∀ x, conj (ψ x) = ψ x)
    (hψ : ∀ x y, ‖ψ x - ψ y‖ ≤ 4*J*dist x y) (u : UnitTorusL2) :
    -(⟪u,kernelDoubleCommutator k.operator (torusMultiplication ψ) u⟫_ℂ).re / 2 ≤
      8*J^2*E*‖u‖^2 := by
  let μ : Measure UnitTorus := volume
  let Q (z : UnitTorus × UnitTorus) := ‖k.N z‖ * dist z.1 z.2 ^ 2
  have hQ (z : UnitTorus × UnitTorus) : 0 ≤ Q z := by dsimp [Q]; positivity
  have hQm : Measurable Q := k.measurable.norm.mul ((measurable_fst.dist measurable_snd).pow_const _)
  have hD (z : UnitTorus × UnitTorus) :
      ‖Q z‖ ≤ k.B*(Metric.diam (Set.univ : Set UnitTorus))^2 := by
    rw [Real.norm_of_nonneg (hQ z)]
    exact mul_le_mul (k.bounded z) (pow_le_pow_left₀ dist_nonneg
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)) 2)
      (sq_nonneg _) k.bound_nonneg
  have ⟨hLeft, hRight⟩ := weightedTorusKernel_square_integrable hQm hD u
  let f (z : UnitTorus × UnitTorus) := conj (u z.1) * k.N z * u z.2 * (ψ z.1 - ψ z.2)^2
  let g (z : UnitTorus × UnitTorus) : ℝ := Q z * ‖u z.1‖^2 + Q z * ‖u z.2‖^2
  have hDom (z : UnitTorus × UnitTorus) : ‖f z‖ ≤ 8*J^2*g z := by
    simp only [f,g,norm_mul,Complex.norm_conj,norm_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hψ _ _) 2)
      (by positivity)).trans ?_
    have he := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 8*J^2) (hQ z))
      (sq_nonneg (‖u z.1‖ - ‖u z.2‖))
    dsimp [Q] at he ⊢
    linarith only [he]
  have hg : Integrable g (μ.prod μ) := hLeft.add hRight
  have hU : Integrable (fun x : UnitTorus ↦ ‖u x‖ ^ 2) μ := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have h₁ : (∫ z, Q z * ‖u z.1‖ ^ 2 ∂(μ.prod μ)) ≤ E * ‖u‖ ^ 2 := by
    rw [integral_prod _ hLeft, ← complexL2_integral_norm_sq, ← integral_const_mul]
    apply integral_mono_ae hLeft.integral_prod_left (hU.const_mul E)
    filter_upwards [k.row] with x hx
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have h₂ : (∫ z, Q z * ‖u z.2‖ ^ 2 ∂(μ.prod μ)) ≤ E * ‖u‖ ^ 2 := by
    rw [integral_prod_symm _ hRight, ← complexL2_integral_norm_sq, ← integral_const_mul]
    apply integral_mono_ae hRight.integral_prod_right (hU.const_mul E)
    filter_upwards [k.column] with y hy
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  rw [Moments.operator,inner_cutoff ψ hr k.measurable k.bound_nonneg k.bounded u]
  change -(∫ z, f z ∂(μ.prod μ)).re / 2 ≤ _
  have hFinal := norm_integral_le_of_norm_le (f := f)
    (hg.const_mul (8*J^2)) (.of_forall hDom)
  rw [integral_const_mul,show (∫ z, g z ∂(μ.prod μ)) = _ from integral_add hLeft hRight] at hFinal
  have hRe := (neg_le_abs (∫ z, f z ∂(μ.prod μ)).re).trans (Complex.abs_re_le_norm _)
  linarith only [hRe,hFinal,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 8*J^2)]

theorem kernel {E J : ℝ} {T : UnitTorusOperator} (hm : HasMoment T E)
    (ht : ∀ u v, ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ)
    {ψ : C(UnitTorus, ℂ)} (hs : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x)))
    (hr : ∀ x, conj (ψ x) = ψ x) (hJ : 0 ≤ J)
    (hjet : ∀ i x, ‖unitCutoffJet ψ i 1 x‖ ≤ J) (u : UnitTorusL2) :
    let M := torusMultiplication ψ
    (⟪T (M u),M u⟫_ℂ).re - (⟪M (T u),M u⟫_ℂ).re ≤ 8*J^2*E*‖u‖^2 := by
  intro M
  have he : -(⟪u,kernelDoubleCommutator T M u⟫_ℂ).re / 2 ≤ 8*J^2*E*‖u‖^2 := by
    obtain ⟨k,rfl⟩ := hm
    exact commutator k ψ hr (norm_unitTorusCutoff_sub_le_of_jet_bound ψ hs hJ hjet) u
  have sym : ∀ x y, ⟪x,M y⟫_ℂ = ⟪M x,y⟫_ℂ := torusMultiplication_symmetric ψ hr
  simp only [kernelDoubleCommutator,inner_add_right,inner_sub_right,Complex.add_re,
    Complex.sub_re,sym] at he
  have hr' : (⟪M (M u),T u⟫_ℂ).re = (⟪M (T u),M u⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re,sym]
  rw [← ht u,sym (T u),hr',← ht (M u)] at he
  linarith only [he]

end Critical.Shield.Alarm.Morrey


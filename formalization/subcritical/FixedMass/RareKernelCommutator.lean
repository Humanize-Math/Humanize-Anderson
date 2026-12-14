import FixedMass.ScreeningCorrectionWeighted
import FixedMass.TerminalMultipliers

/-! A first cutoff commutator estimate from a kernel's exponential moment. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem norm_torusKernel_cutoff_commutator_le
    {K : UnitTorus × UnitTorus → ℂ} (hK : Continuous K)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B)
    {r β C : ℝ} (hr : 0 < r) (hβ : 0 < β) (hC : 0 ≤ C)
    (hRow : ∀ x : UnitTorus, (∫ y : UnitTorus, ‖K (x,y)‖*Real.exp (β*(dist x y/r))) ≤ C)
    (hCol : ∀ y : UnitTorus, (∫ x : UnitTorus, ‖K (x,y)‖*Real.exp (β*(dist x y/r))) ≤ C)
    (χ : C(UnitTorus,ℂ)) (hχ : ∀ x, conj (χ x) = χ x)
    (κ : ℝ≥0) (hκ : LipschitzWith κ χ) :
    let M := torusMultiplication χ
    let L : UnitTorusOperator := boundedIntegralKernelOperator hK.measurable hB₀ hB
    ‖M*L-L*M‖ ≤ (κ : ℝ)*r/β*C := by
  intro M L
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let K' (z : UnitTorus × UnitTorus) := K z*(χ z.1-χ z.2)
  let Q (z : UnitTorus × UnitTorus) :=
    ((κ : ℝ)*r/β)*(‖K z‖*Real.exp (β*(dist z.1 z.2/r)))
  have hK' : Continuous K' := hK.mul ((χ.continuous.comp continuous_fst).sub (χ.continuous.comp continuous_snd))
  have hQ : Continuous Q := continuous_const.mul (hK.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _))))
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  have hDom (z : UnitTorus × UnitTorus) : ‖K' z‖ ≤ Q z := by
    dsimp only [K',Q]
    rw [norm_mul]
    have hLip : ‖χ z.1-χ z.2‖ ≤ (κ : ℝ)*dist z.1 z.2 := by
      rw [← dist_eq_norm]
      exact hκ.dist_le_mul _ _
    have hExp : β*(dist z.1 z.2/r) ≤ Real.exp (β*(dist z.1 z.2/r)) := by
      linarith only [Real.add_one_le_exp (β*(dist z.1 z.2/r))]
    have hFactor : (κ : ℝ)*dist z.1 z.2 ≤ ((κ : ℝ)*r/β)*Real.exp (β*(dist z.1 z.2/r)) := by
      have h := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ (κ : ℝ)*r/β)
      refine le_trans (le_of_eq ?_) h
      field_simp [hr.ne',hβ.ne']
      ring
    exact (mul_le_mul_of_nonneg_left (hLip.trans hFactor) (norm_nonneg _)).trans_eq (by ring)
  have hRow' (x : UnitTorus) : (∫ y : UnitTorus, Q (x,y)) ≤ (κ : ℝ)*r/β*C := by
    dsimp only [Q,Prod.fst,Prod.snd]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hRow x) (by positivity)
  have hCol' (y : UnitTorus) : (∫ x : UnitTorus, Q (x,y)) ≤ (κ : ℝ)*r/β*C := by
    dsimp only [Q,Prod.fst,Prod.snd]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCol y) (by positivity)
  have hPair (u v : UnitTorusL2) : ⟪v,M (L u)-L (M u)⟫_ℂ =
      ∫ z : UnitTorus × UnitTorus, conj (v z.1)*K' z*u z.2 ∂μ := by
    rw [inner_sub_right,torusMultiplication_symmetric χ hχ]
    change ⟪M v,L u⟫_ℂ-⟪v,L (M u)⟫_ℂ = _
    dsimp only [L]
    rw [boundedIntegralKernelOperator_inner hK.measurable hB₀ hB,
      boundedIntegralKernelOperator_inner hK.measurable hB₀ hB,
      ← integral_sub (complexTorusKernelPair_integrable hK.measurable hB (M v) u)
        (complexTorusKernelPair_integrable hK.measurable hB v (M u))]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (torusMultiplication_coe χ v),
      Measure.quasiMeasurePreserving_snd.ae (torusMultiplication_coe χ u)] with z hv hu
    change M v z.1 = χ z.1 * v z.1 at hv
    change M u z.2 = χ z.2 * u z.2 at hu
    change conj (M v z.1)*K z*u z.2-conj (v z.1)*K z*M u z.2 = _
    rw [hv,hu,map_mul,hχ]
    dsimp only [K']
    ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let v := M (L u)-L (M u)
  have h := norm_integral_torusKernel_pair_le_of_schur hK'.measurable hQ.measurable
    (by positivity : 0 ≤ (κ : ℝ)*r/β*C)
    (fun z => (Real.le_norm_self _).trans (hD z (mem_univ _))) hDom hRow' hCol' u v
  change ‖v‖ ≤ (κ : ℝ)*r/β*C*‖u‖
  rw [← hPair u v] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ (κ : ℝ)*r/β*C*‖v‖*‖u‖ at h
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_sq,pow_two,mul_right_comm ((κ : ℝ)*r/β*C)] at h
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

theorem exists_freeCorrection_commutator_bound {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 →
      ∀ (χ : C(UnitTorus,ℂ)), (∀ x, conj (χ x) = χ x) →
      ∀ κ : ℝ≥0, LipschitzWith κ χ →
      let M := torusMultiplication χ
      let L := freeCorrection m (r^2) hm (pow_pos hr 2)
      ‖M*L-L*M‖ ≤ C*(κ : ℝ)/r := by
  obtain ⟨β,C,hβ,hC,hSchur⟩ := exists_freeCorrectionKernel_exponential_schur_bound hm
  refine ⟨C/β,by positivity,?_⟩
  intro r hr hr₁ hSmall χ hχ κ hκ M L
  let K := freeCorrectionKernel m (r^2)
  have hK : Continuous K := continuous_freeCorrectionKernel hm (pow_pos hr 2)
  have hB₀ : 0 ≤ ∑' k : Grid 4, correctionSymbol (r^2) (massiveFrequency m k) :=
    tsum_nonneg fun k => (correctionSymbol_pos (pow_pos hr 2) (massiveFrequency_pos hm k)).le
  obtain ⟨hRow,hCol⟩ := hSchur hr hr₁ hSmall
  have h := norm_torusKernel_cutoff_commutator_le hK hB₀ (freeCorrectionKernel_norm_le hm (pow_pos hr 2))
    hr hβ (div_nonneg hC (sq_nonneg r)) hRow hCol χ hχ κ hκ
  rw [← freeCorrection_eq_integralKernel hm (pow_pos hr 2)] at h
  exact h.trans_eq (by field_simp [hr.ne',hβ.ne']; ring)

end FixedMass

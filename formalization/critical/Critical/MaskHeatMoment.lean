import Critical.MaskMomentHeat
import PAM4D.BoundedKernelComposition

/-! A masked pair of cut heat kernels is dominated by heat at the sum
of the two times. Reflection of the first factor makes this argument
valid without requiring symmetry of the cutoff. -/
noncomputable section
namespace Critical.Shield
open FixedMass PAM4D MeasureTheory Screen.CutHeat
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

private abbrev μ : Measure UnitTorus := volume

private theorem reflected {K : UnitTorus × UnitTorus → ℂ}
    (hk : Measurable K) {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    {J : UnitTorus × UnitTorus → ℂ} (hj : Measurable J)
    (hJ : ∀ z, ‖J z‖ ≤ B) (he : ∀ z, J z = conj (K z.swap)) :
    (boundedIntegralKernelOperator (μ := μ) hk hb hK).adjoint =
      boundedIntegralKernelOperator hj hb hJ := by
  ext f : 1
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,
    boundedIntegralKernelOperator_inner,boundedIntegralKernelOperator_inner,← integral_conj,
    ← integral_prod_swap]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp only [he,map_mul,starRingEnd_self_apply,Prod.fst_swap,Prod.snd_swap]
  ring

private theorem two_step {σ : ℝ} (hσ : 0 < σ)
    {K J : UnitTorus × UnitTorus → ℂ} (hk : Measurable K) (hj : Measurable J)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B) (hJ : ∀ z, ‖J z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ H σ z) (hv : ∀ z, ‖J z‖ ≤ H σ z) :
    HasMoment (boundedIntegralKernelOperator hk hb hK *
      boundedIntegralKernelOperator hj hb hJ) (64*σ) := by
  have hc : Continuous (H σ) :=
    (uvCompactTorusHeat4_continuous hσ).comp (continuous_fst.sub continuous_snd)
  have he (z : UnitTorus × UnitTorus) :
      ‖boundedKernelCompose μ K J z‖ ≤ H (σ+σ) z := by
    have hh : Continuous (fun x : UnitTorus => H σ (z.1,x) * H σ (x,z.2)) :=
      (hc.comp (continuous_const.prodMk continuous_id)).mul
        (hc.comp (continuous_id.prodMk continuous_const))
    have hi := hh.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun x => norm_nonneg _) hi (.of_forall fun x => ?_)).trans_eq
        (compactTorusHeat4_semigroup 1 hσ hσ z.1 z.2))
    simp only [norm_mul]
    exact mul_le_mul (hu _) (hv _) (norm_nonneg _) (heat_nonneg _ _)
  obtain ⟨B',hb',hbnd⟩ := torusHeatKernel_bounded (L := 1) (add_pos hσ hσ)
  have hh (z) : ‖boundedKernelCompose μ K J z‖ ≤ B' :=
    (he z).trans ((heat_norm _ _).symm.trans_le (hbnd z))
  rw [boundedIntegralKernelOperator_mul hk hj hb hb hb' hK hJ hh,
    show 64*σ = 32*(σ+σ) by ring]
  exact heat_moment (add_pos hσ hσ) _ hb' hh he

theorem masked_heat {σ : ℝ} (hσ : 0 < σ)
    {K : UnitTorus × UnitTorus → ℂ} (hk : Measurable K)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ H σ z) (m : C(UnitTorus, ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) :
    HasMoment ((boundedIntegralKernelOperator hk hb hK).adjoint * Screen.multiplication m *
      boundedIntegralKernelOperator hk hb hK) (64*σ) := by
  let J := fun z : UnitTorus × UnitTorus => conj (K z.swap)
  have hj : Measurable J := Complex.continuous_conj.measurable.comp (hk.comp measurable_swap)
  have hJ (z) : ‖J z‖ ≤ B := by unfold J; rw [Complex.norm_conj]; exact hK _
  have hv (z) : ‖J z‖ ≤ H σ z := by
    unfold J
    rw [Complex.norm_conj]
    refine (hu _).trans_eq ?_
    change compactTorusHeat4 1 σ (z.2-z.1) = compactTorusHeat4 1 σ (z.1-z.2)
    rw [← neg_sub,compactTorusHeat4_even]
  let g : C(UnitTorus, ℂ) := ⟨fun x => (m x : ℂ),Complex.continuous_ofReal.comp m.continuous⟩
  have hg (z : UnitTorus × UnitTorus) : ‖J z * g z.2‖ ≤ ‖J z‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    change ‖(m z.2 : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg (hm _).1]
    exact (hm _).2
  have hW (f : UnitTorusL2) :
      (⇑(Screen.multiplication m f)) =ᵐ[μ] fun x => g x * f x :=
    torusMultiplication_coe g f
  rw [reflected hk hb hK hj hJ (fun _ => rfl),
    boundedIntegralKernelOperator_mul_pointwise hj hb hb hJ g.continuous.measurable
      (Screen.multiplication m) hW (fun z => (hg z).trans (hJ z))]
  exact two_step hσ _ hk hb _ hK (fun z => (hg z).trans (hv z)) hu

theorem correction_moment {M t σ n : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hσ : 0 < σ) (he : σ = t/n^2) {χ : UnitTorus × UnitTorus → ℝ}
    (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (m : C(UnitTorus, ℝ)) (hb : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) :
    HasMoment (Screen.correction M t (operator hσ hm hc) (Screen.multiplication m)) (64*M/n^2) := by
  have hu := torusHeatKernel_bounded (L := 1) hσ
  have h := masked_heat hσ (Screen.CutHeat.kernel_measurable σ hm) hu.choose_spec.1
    (fun z => (kernel_norm_le σ hc z).trans (hu.choose_spec.2 z))
    (fun z => (kernel_norm_le σ hc z).trans_eq (heat_norm σ z)) m hb
  have h' := h.smul (div_nonneg hM ht.le)
  rw [show M/t*(64*σ) = 64*M/n^2 by
    rw [he,show M/t * (64 * (t/n^2)) = M*64/n^2 * (t/t) by ring,
      div_self ht.ne',mul_one,mul_comm M]] at h'
  exact h'

end Critical.Shield


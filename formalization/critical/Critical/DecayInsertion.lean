import Critical.DecayHeat
import Critical.SeedMask
import PAM4D.BoundedKernelComposition

/-! The exponential conjugation estimate for full and partially
selected cells. Only measurability and the pointwise mask bound are
used in composing the two short kernels. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Screen.CutHeat
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

private abbrev μ : Measure UnitTorus := volume

variable {ψ : C(UnitTorus, ℝ)} {k σ t M n : ℝ}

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

private theorem two_step (h : Gauge ψ k) (hσ : 0 < σ) (hsmall : σ*(4*k)^2 ≤ 1)
    {K J : UnitTorus × UnitTorus → ℂ} (hk : Measurable K) (hj : Measurable J)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B) (hJ : ∀ z, ‖J z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ H σ z) (hv : ∀ z, ‖J z‖ ≤ H σ z) :
    Cost (boundedIntegralKernelOperator hk hb hK *
      boundedIntegralKernelOperator hj hb hJ) ψ (8*k^2*(512*Real.exp 4*σ)) := by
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
  rw [boundedIntegralKernelOperator_mul hk hj hb hb hb' hK hJ hh]
  exact heat_cost h hσ hsmall _ hb' hh (fun z => by rw [two_mul]; exact he z)

structure Multiplier (T : UnitTorusOperator) where
  m : UnitTorus → ℂ
  meas : Measurable m
  bound : ∀ x, ‖m x‖ ≤ 1
  acts : ∀ f : UnitTorusL2, ⇑(T f) =ᵐ[μ] fun x => m x * f x

def cells {Z : Type*} [MeasurableSpace Z] {r : ℕ}
    (b : Seed.CellsData Z r) (x : Cells.Mask r) (ω : Z) : Multiplier (b.K x ω) where
  m := (b.region x).indicator (fun z => (b.m ω z : ℂ))
  meas := (Complex.continuous_ofReal.comp (b.m ω).continuous).measurable.indicator
    (b.measurable_region x)
  bound z := by
    by_cases hz : z ∈ b.region x
    · rw [Set.indicator_of_mem hz,Complex.norm_real,Real.norm_of_nonneg (b.range ω z).1]
      exact (b.range ω z).2
    · rw [Set.indicator_of_not_mem hz,norm_zero]
      exact zero_le_one
  acts f := by
    filter_upwards [b.apply_ae x ω f] with z hz
    rw [hz]
    by_cases he : x (b.label z) = true
    · rw [if_pos he,Set.indicator_of_mem (show z ∈ b.region x from he)]
    · rw [if_neg he,Set.indicator_of_not_mem (show z ∉ b.region x from he),zero_mul]

private theorem masked (h : Gauge ψ k) (hσ : 0 < σ) (hsmall : σ*(4*k)^2 ≤ 1)
    {K : UnitTorus × UnitTorus → ℂ} (hk : Measurable K)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ H σ z) {T : UnitTorusOperator} (b : Multiplier T) :
    Cost ((boundedIntegralKernelOperator hk hb hK).adjoint * T *
      boundedIntegralKernelOperator hk hb hK) ψ (8*k^2*(512*Real.exp 4*σ)) := by
  let J := fun z : UnitTorus × UnitTorus => conj (K z.swap)
  have hj : Measurable J := Complex.continuous_conj.measurable.comp (hk.comp measurable_swap)
  have hJ (z) : ‖J z‖ ≤ B := by unfold J; rw [Complex.norm_conj]; exact hK _
  have hv (z) : ‖J z‖ ≤ H σ z := by
    unfold J
    rw [Complex.norm_conj]
    refine (hu _).trans_eq ?_
    change compactTorusHeat4 1 σ (z.2-z.1) = compactTorusHeat4 1 σ (z.1-z.2)
    rw [← neg_sub,compactTorusHeat4_even]
  have hg (z : UnitTorus × UnitTorus) : ‖J z * b.m z.2‖ ≤ ‖J z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (b.bound _)
  rw [reflected hk hb hK hj hJ (fun _ => rfl),
    boundedIntegralKernelOperator_mul_pointwise hj hb hb hJ b.meas T b.acts
      (fun z => (hg z).trans (hJ z))]
  exact two_step h hσ hsmall _ hk hb _ hK (fun z => (hg z).trans (hv z)) hu

def fee (M n : ℝ) := 4096*Real.exp 4*M/n^2

theorem insertion (h : Gauge ψ k) (hM : 0 ≤ M) (ht : 0 < t)
    (hσ : 0 < σ) (he : σ = t/n^2) (hsmall : σ*(4*k)^2 ≤ 1)
    {χ : UnitTorus × UnitTorus → ℝ} (hm : Measurable χ)
    (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) {T : UnitTorusOperator} (b : Multiplier T) :
    Cost (Screen.correction M t (operator hσ hm hc) T) ψ (k^2*fee M n) := by
  have hu := torusHeatKernel_bounded (L := 1) hσ
  have hh := masked h hσ hsmall (Screen.CutHeat.kernel_measurable σ hm) hu.choose_spec.1
    (fun z => (kernel_norm_le σ hc z).trans (hu.choose_spec.2 z))
    (fun z => (kernel_norm_le σ hc z).trans_eq (heat_norm σ z)) b
  have hr := hh.scale (div_nonneg hM ht.le)
  rw [show M/t*(8*k^2*(512*Real.exp 4*σ)) = k^2*fee M n by
    rw [he,fee,show M/t*(8*k^2*(512*Real.exp 4*(t/n^2))) =
      k^2*(4096*Real.exp 4*M/n^2)*(t/t) by ring,div_self ht.ne',mul_one]] at hr
  exact hr

end Critical.Decay


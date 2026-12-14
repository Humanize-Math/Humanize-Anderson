import FixedMass.PhysicalMarkedContractionSwap
import FixedMass.MarkedKernelForm
import FixedMass.PhysicalMarkedZeroModeRegular

/-! Symmetry of the frozen physical fields and reality of the two zero
modes used in the response defect. -/

open Function MeasureTheory PAM4D Complex
open scoped FixedMass Classical InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem cutoffHeatLog_inner_symmetric {m r₀ : ℝ} (hr : 0 < r₀) (s : ℝ)
    (f g : UnitTorusL2) :
    ⟪cutoffHeatLog m hr s f,g⟫_ℂ = ⟪f,cutoffHeatLog m hr s g⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  let τ := cutoffTime r₀ s
  have hτ : 0 < τ := cutoffTime_pos hr s
  rw [← e.inner_map_map (cutoffHeatLog m hr s f) g,← e.inner_map_map f (cutoffHeatLog m hr s g),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  change ⟪e ((2*τ) • massiveHeat m τ hτ f) k,e g k⟫_ℂ =
    ⟪e f k,e ((2*τ) • massiveHeat m τ hτ g) k⟫_ℂ
  have hrepr (v : UnitTorusL2) : e ((2*τ) • massiveHeat m τ hτ v) k =
      ((2*τ : ℝ) : ℂ)*(freeHeatSymbol τ (massiveFrequency m k):ℂ)*e v k := by
    change e (((2*τ : ℝ) : ℂ) • massiveHeat m τ hτ v) k = _
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply]
    rw [show e (massiveHeat m τ hτ v) k = (freeHeatSymbol τ (massiveFrequency m k):ℂ)*e v k
       from massiveHeat_repr hτ v k]
    simp only [smul_eq_mul,mul_assoc]
  rw [hrepr,hrepr]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem effectiveMarked_inner_symmetric_of_screened {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hI : IsUnit (1-U*cutoffGreen m τ hm hτ))
    (hU : ∀ f g : UnitTorusL2, ⟪U f,g⟫_ℂ = ⟪f,U g⟫_ℂ)
    (f g : UnitTorusL2) :
    ⟪effectiveMarked (cutoffGreen m τ hm hτ) U f,g⟫_ℂ =
      ⟪f,effectiveMarked (cutoffGreen m τ hm hτ) U g⟫_ℂ := by
  let J := effectiveMarked (cutoffGreen m τ hm hτ) U
  let R := screenedInverse m τ hm hτ U
  let W := (1+R*U : UnitTorusOperator)
  have h (x y : UnitTorusL2) : ⟪x,J y⟫_ℂ = ⟪W x,W y⟫_ℂ :=
    effectiveMarked_inner_eq_solution_inner hm hτ hI hU x y
  change ⟪J f,g⟫_ℂ = ⟪f,J g⟫_ℂ
  calc
    _ = conj ⟪g,J f⟫_ℂ := (inner_conj_symm _ _).symm
    _ = _ := by simp only [h,inner_conj_symm]

theorem physicalMarkedClockMass_conj_eq_self {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ s : ℝ} (hm : 0 < m) (hr : 0 < r₀) (U : Ω → UnitTorusOperator)
    (hI : ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s))
    (hU : ∀ ω (f g : UnitTorusL2), ⟪U ω f,g⟫_ℂ = ⟪f,U ω g⟫_ℂ) :
    conj (physicalMarkedClockMass P (r₀ := r₀) hm U s) = physicalMarkedClockMass P (r₀ := r₀) hm U s := by
  let τ := cutoffTime r₀ s
  have hτ : 0 < τ := cutoffTime_pos hr s
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m τ hm hτ := cutoffGreenPath_of_pos hm hτ
  rw [physicalMarkedClockMass,hK,← integral_conj]
  exact integral_congr_ae (.of_forall fun ω =>
    conj_kernelPair_swap_of_inner_symmetric _ (effectiveMarked_inner_symmetric_of_screened hm hτ
      (by rw [← hK]; exact hI ω) (hU ω)) _ _)

theorem physicalArityFullMass_two_conj_eq_self_of_symmetric {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω => V ω f)) (hVb : ∀ ω, ‖V ω‖ ≤ M)
    (hVA : ∀ ω (f g : UnitTorusL2), ⟪V ω f,g⟫_ℂ = ⟪f,V ω g⟫_ℂ) :
    conj (physicalArityFullMass P ht V 2) = physicalArityFullMass P ht V 2 := by
  let e := torusOperatorFourierBasis 1 0
  let X (ω : Ω) := kernelPair (V ω) e e
  have hX (ω : Ω) : conj (X ω) = X ω :=
    conj_kernelPair_swap_of_inner_symmetric (V ω) (hVA ω) e e
  rw [physicalArityFullMass_two_eq_testedCovariance P ht hM V hV hVb,physicalTestedCovariance]
  change conj ((∫ ω,X ω*X ω ∂P)-(∫ ω,X ω ∂P)*(∫ ω,X ω ∂P)) =
    (∫ ω,X ω*X ω ∂P)-(∫ ω,X ω ∂P)*(∫ ω,X ω ∂P)
  have h₁ : conj (∫ ω,X ω ∂P) = ∫ ω,X ω ∂P := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall hX)
  have h₂ : conj (∫ ω,X ω*X ω ∂P) = ∫ ω,X ω*X ω ∂P := by
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    change conj (X ω*X ω) = X ω*X ω
    rw [map_mul,hX]
  rw [map_sub,map_mul,h₁,h₂]

end FixedMass

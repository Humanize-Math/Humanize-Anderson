import FixedMass.PhysicalMarkedZeroModeDefect
import FixedMass.PhysicalMarkedMixedTreeContraction
import FixedMass.PhysicalMixedConnectorMean
import FixedMass.PhysicalArityMassModels

/-! In the marked zero-mode equation the two mixed contractions are
complex conjugates. Their errors against the real principal mass
therefore have the same size. -/

open Function MeasureTheory PAM4D Set Complex
open scoped FixedMass Classical InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem conj_kernelPair_swap_of_inner_symmetric (A : UnitTorusOperator)
    (hA : ∀ f g : UnitTorusL2, ⟪A f,g⟫_ℂ = ⟪f,A g⟫_ℂ) (f g : UnitTorusL2) :
    conj (kernelPair A f g) = kernelPair A g f := by
  rw [kernelPair,inner_conj_symm,hA]
  rfl

theorem conj_kernelPair_joined_swap (A H B : UnitTorusOperator)
    (hA : ∀ f g : UnitTorusL2, ⟪A f,g⟫_ℂ = ⟪f,A g⟫_ℂ)
    (hH : ∀ f g : UnitTorusL2, ⟪H f,g⟫_ℂ = ⟪f,H g⟫_ℂ)
    (hB : ∀ f g : UnitTorusL2, ⟪B f,g⟫_ℂ = ⟪f,B g⟫_ℂ) (e : UnitTorusL2) :
    conj (kernelPair (A*H*B) e e) = kernelPair (B*H*A) e e := by
  change conj ⟪e,A (H (B e))⟫_ℂ = ⟪e,B (H (A e))⟫_ℂ
  rw [inner_conj_symm,hA,hH,hB]

set_option maxHeartbeats 1600000 in
theorem physicalMarkedMixedUpwardMass_conj_swap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (s : ℝ) (hM : 0 ≤ M)
    (A B : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ f, Measurable (fun ω => B ω f))
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M)
    (hAA : ∀ ω (f g : UnitTorusL2), ⟪A ω f,g⟫_ℂ = ⟪f,A ω g⟫_ℂ)
    (hBA : ∀ ω (f g : UnitTorusL2), ⟪B ω f,g⟫_ℂ = ⟪f,B ω g⟫_ℂ)
    (hH : ∀ f g : UnitTorusL2, ⟪cutoffHeatLog m hr s f,g⟫_ℂ = ⟪f,cutoffHeatLog m hr s g⟫_ℂ) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let r := r₀*Real.exp s
    let F (A₁ A₂ : Ω → UnitTorusOperator) :=
      physicalRelativeCumulant P ht (![A₁,A₂] : Fin 2 → _) coarseCovarianceOrder
    (∀ a x, physicalHeatCumulant P ht (![A,B] : Fin 2 → _) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (![A,B] : Fin 2 → _) x) →
    (∀ a x, physicalHeatCumulant P ht (![B,A] : Fin 2 → _) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (![B,A] : Fin 2 → _) x) →
    (∀ a (z : UnitTorus × UnitTorus), (∫ ω,physicalHeatSmoothedKernel ht (A ω) (a+z.1,a+z.2) ∂P) =
      ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P) →
    (∀ a (z : UnitTorus × UnitTorus), (∫ ω,physicalHeatSmoothedKernel ht (B ω) (a+z.1,a+z.2) ∂P) =
      ∫ ω,physicalHeatSmoothedKernel ht (B ω) z ∂P) →
    conj (physicalMarkedMixedUpwardMass m α r (F A B)) = physicalMarkedMixedUpwardMass m α r (F B A) := by
  intro τ ht r F hAB hBA' hAS hBS
  let e := torusOperatorFourierBasis 1 0
  let a := ∫ ω,kernelPair (A ω) e e ∂P
  let b := ∫ ω,kernelPair (B ω) e e ∂P
  let H := cutoffHeatLog m hr s
  let d : ℂ := ((2*τ*Real.exp (-(τ*m)) : ℝ) : ℂ)
  let K := physicalResidualConnector m α τ
  let X := ∫ z,K (z 0-z 1)*F A B z
  let Y := ∫ z,K (z 0-z 1)*F B A z
  have hτ : τ = r^2 := by
    dsimp only [τ,cutoffTime,r]
    rw [mul_pow,← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
  have hX : (∫ ω,kernelPair (A ω*H*B ω) e e ∂P) = d*(a*b)+X :=
    physicalJoinedOperator_expected_constantMode_eq_mixedCovariance (m := m) P hr hα hα' s hM
      A B hA hB hAb hBb hAB hAS hBS
  have hY : (∫ ω,kernelPair (B ω*H*A ω) e e ∂P) = d*(b*a)+Y :=
    physicalJoinedOperator_expected_constantMode_eq_mixedCovariance (m := m) P hr hα hα' s hM
      B A hB hA hBb hAb hBA' hBS hAS
  have ha : conj a = a := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun ω => conj_kernelPair_swap_of_inner_symmetric (A ω) (hAA ω) e e)
  have hb : conj b = b := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun ω => conj_kernelPair_swap_of_inner_symmetric (B ω) (hBA ω) e e)
  have hd : conj d = d := Complex.conj_ofReal _
  have hXY : conj (∫ ω,kernelPair (A ω*H*B ω) e e ∂P) =
      ∫ ω,kernelPair (B ω*H*A ω) e e ∂P := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun ω => conj_kernelPair_joined_swap _ _ _ (hAA ω) hH (hBA ω) e)
  rw [hX,hY,map_add,map_mul,map_mul,hd,ha,hb,mul_comm b a] at hXY
  have h : conj X = Y := add_left_cancel hXY
  change conj (∫ z,physicalResidualConnector m α (r^2) (z 0-z 1)*F A B z) =
    ∫ z,physicalResidualConnector m α (r^2) (z 0-z 1)*F B A z
  rw [← hτ]
  exact h

theorem norm_physicalMarkedMixedTreeMass_sub_of_conj {m τ : ℝ} {a b X Y : ℂ}
    (ha : conj a = a) (hb : conj b = b) (hXY : conj X = Y) :
    ‖Y-physicalMarkedMixedTreeMass m τ a b‖ = ‖X-physicalMarkedMixedTreeMass m τ a b‖ := by
  have h : conj (physicalMarkedMixedTreeMass m τ a b) = physicalMarkedMixedTreeMass m τ a b := by
    simp only [physicalMarkedMixedTreeMass,map_mul,Complex.conj_ofReal,ha,hb]
  calc
    _ = ‖conj (X-physicalMarkedMixedTreeMass m τ a b)‖ := by rw [map_sub,hXY,h]
    _ = _ := Complex.norm_conj _

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedZeroMode_singleProfileDefect_le {m α : ℝ}
    (hm : 0 ≤ m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → r^2 ≤ 1/2 →
      ∀ (a b j : ℂ), conj b = b → conj j = j →
      ∀ (F₀ F₁ : (Fin 3 → UnitTorus) → ℂ), Integrable F₁ →
      let E := F₁-(b*j) • physicalMarkedMixedTreeProfile α r true
      let M₀ := physicalMarkedMixedUpwardMass m α r F₀
      let M₁ := physicalMarkedMixedUpwardMass m α r F₁
      conj M₁ = M₀ →
      ‖4*(Real.exp (-(m*r^2)) : ℂ)*a*j+M₀+M₁-2*(heatContractionConstant : ℂ)*b*j‖ ≤
        C*(scaledCumulantNorm (-2) r E+‖a+(heatContractionConstant : ℂ)*b‖*‖j‖+
          r^2*‖b‖*‖j‖) := by
  obtain ⟨A,hA,hMode⟩ := exists_physicalMarkedZeroMode_defect_le hm
  obtain ⟨B,hB,hMass⟩ := exists_physicalMarkedMixedUpwardMass_sub_tree_le hα hα'
  let C := A+2*B+4
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro r hr hr₁ hr₂ a b j hb hj F₀ F₁ hF E M₀ M₁ hConj
  have h := hMode (sq_pos_of_pos hr) hr₂ a b j M₀ M₁
  have hEq := norm_physicalMarkedMixedTreeMass_sub_of_conj (m := m) (τ := r^2) hb hj hConj
  dsimp only at h
  rw [hEq] at h
  have hM : ‖M₁-physicalMarkedMixedTreeMass m (r^2) b j‖ ≤ B*scaledCumulantNorm (-2) r E :=
    hMass hm hr hr₁ true F₁ hF b j
  have hC₀ : A ≤ C := by dsimp only [C]; linarith
  have hC₁ : 2*B ≤ C := by dsimp only [C]; linarith
  have hC₂ : 4 ≤ C := by dsimp only [C]; linarith
  refine h.trans ((add_le_add (add_le_add (add_le_add hM hM) le_rfl) le_rfl).trans ?_)
  let u := scaledCumulantNorm (-2) r E
  let v := ‖a+(heatContractionConstant : ℂ)*b‖*‖j‖
  let w := r^2*‖b‖*‖j‖
  have hL : B*u+B*u+4*‖a+(heatContractionConstant:ℂ)*b‖*‖j‖+A*r^2*‖b‖*‖j‖ =
      (2*B)*u+4*v+A*w := by dsimp only [v,w]; ring
  change B*u+B*u+4*‖a+(heatContractionConstant:ℂ)*b‖*‖j‖+A*r^2*‖b‖*‖j‖ ≤ C*(u+v+w)
  rw [hL,mul_add,mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₁ (scaledCumulantNorm_nonneg hr _ _))
    (mul_le_mul_of_nonneg_right hC₂ (by dsimp only [v]; positivity)))
    (mul_le_mul_of_nonneg_right hC₀ (by dsimp only [w]; positivity))

end FixedMass

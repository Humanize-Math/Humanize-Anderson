import FixedMass.PhysicalMarkedClockSymmetric
import FixedMass.PhysicalMarkedMixedIntervalSource
import FixedMass.PhysicalMarkedValidStationarity

/-! The exact marked clock drift in terms of its two contracted
covariances, at the same physical time as the mixed defect. -/

open Function MeasureTheory PAM4D Set Complex
open scoped FixedMass Classical InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalMarkedClockMassDerivative_eq_contractions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (s : ℝ) (hM : 0 ≤ M)
    (U : Ω → UnitTorusOperator) :
    let τ := cutoffTime r₀ s
    let r := r₀*Real.exp s
    let ht := mul_pos hα (cutoffTime_pos hr₀ s)
    let V := ordinaryEffectivePath hm r₀ U s
    let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
    let e := torusOperatorMode 1 (0:Grid 4)
    let a := (τ:ℂ)*(∫ ω,kernelPair (V ω) e e ∂P)
    let j := physicalMarkedClockMass P (r₀ := r₀) hm U s
    let F (A B : Ω → UnitTorusOperator) :=
      physicalRelativeCumulant P ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
    (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
    (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
    (∀ a x, physicalHeatCumulant P ht (![V,J] : Fin 2 → _) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (![V,J] : Fin 2 → _) x) →
    (∀ a x, physicalHeatCumulant P ht (![J,V] : Fin 2 → _) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (![J,V] : Fin 2 → _) x) →
    (∀ a (z : UnitTorus × UnitTorus), (∫ ω,physicalHeatSmoothedKernel ht (V ω) (a+z.1,a+z.2) ∂P) =
      ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P) →
    (∀ a (z : UnitTorus × UnitTorus), (∫ ω,physicalHeatSmoothedKernel ht (J ω) (a+z.1,a+z.2) ∂P) =
      ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂P) →
    physicalMarkedClockMassDerivative P hm hr₀ U s =
      4*(Real.exp (-(m*r^2)):ℂ)*a*j+physicalMarkedMixedUpwardMass m α r (F V J)+
        physicalMarkedMixedUpwardMass m α r (F J V) := by
  intro τ r ht V J e a j F hV hJ hVb hJb hVJ hJV hVS hJS
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let H := cutoffHeatLog m hr₀ s
  let d : ℂ := ((2*τ*Real.exp (-(τ*m)):ℝ):ℂ)
  let K := physicalResidualConnector m α τ
  let a₀ := ∫ ω,kernelPair (V ω) e e ∂P
  have hτ : τ = r^2 := by
    dsimp only [τ,cutoffTime,r]
    rw [mul_pow,← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
  have h₀ : (∫ ω,kernelPair (V ω*H*J ω) e e ∂P) = d*(a₀*j)+∫ z,K (z 0-z 1)*F V J z := by
    simpa only [torusOperatorFourierBasis_apply,H,e,d,a₀,j,physicalMarkedClockMass,F,K,τ,J,V] using
      physicalJoinedOperator_expected_constantMode_eq_mixedCovariance (m := m) P hr₀ hα hα' s hM
        V J hV hJ hVb hJb hVJ hVS hJS
  have h₁ : (∫ ω,kernelPair (J ω*H*V ω) e e ∂P) = d*(j*a₀)+∫ z,K (z 0-z 1)*F J V z := by
    simpa only [torusOperatorFourierBasis_apply,H,e,d,a₀,j,physicalMarkedClockMass,F,K,τ,J,V] using
      physicalJoinedOperator_expected_constantMode_eq_mixedCovariance (m := m) P hr₀ hα hα' s hM
        J V hJ hV hJb hVb hJV hJS hVS
  have hInt (A B : Ω → UnitTorusOperator)
      (hA : ∀ u, Measurable (fun ω => A ω u)) (hB : ∀ u, Measurable (fun ω => B ω u))
      (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) :
      Integrable (fun ω => kernelPair (A ω*H*B ω) e e) P := by
    have h meas : Measurable (fun ω => (A ω*H*B ω) meas) :=
      measurable_operator_apply_random A hA (H.continuous.measurable.comp (hB meas))
    refine (integrable_const (‖e‖*(M*‖H‖*M)*‖e‖)).mono' (measurable_kernelPair h e e).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    refine (kernelPair_norm_le _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hAb ω) (norm_nonneg _))) (hBb ω) (norm_nonneg _) (by positivity))
  have hLin (ω : Ω) : kernelPair (physicalMarkedOneGenerator V J H ω) e e =
      kernelPair (J ω*H*V ω) e e+kernelPair (V ω*H*J ω) e e := by
    simp only [physicalMarkedOneGenerator,kernelPair,ContinuousLinearMap.add_apply,inner_add_right]
  change (∫ ω,kernelPair (physicalMarkedOneGenerator V J H ω) e e ∂P) = _
  simp_rw [hLin]
  rw [integral_add (hInt J V hJ hV hJb hVb) (hInt V J hV hJ hVb hJb),h₁,h₀]
  unfold physicalMarkedMixedUpwardMass
  change d*(j*a₀)+(∫ z,K (z 0-z 1)*F J V z)+
    (d*(a₀*j)+(∫ z,K (z 0-z 1)*F V J z)) = _
  dsimp only [a,d,K]
  rw [← hτ,show -(τ*m) = -(m*τ) by ring]
  push_cast
  ring

end FixedMass

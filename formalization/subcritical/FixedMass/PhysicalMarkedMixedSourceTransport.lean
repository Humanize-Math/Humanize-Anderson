import FixedMass.PhysicalMarkedMixedIntervalSource
import FixedMass.PhysicalMarkedMixedRemainderNormTransport
import FixedMass.PhysicalMarkedDefectExtraSources
import FixedMass.PhysicalNonlinearFrozenMoments

/-! Observation-radius transport for the exact marked defect drift,
including the mass and the two moving zero-mode coefficients. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedSourceTransportFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 2700000 in
theorem exists_physicalMarkedMixedClockDefectSource_transport {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ s R M : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀), 0 ≤ M →
      ∀ (U : Ω → UnitTorusOperator),
      let r := r₀*Real.exp s
      ∀ (hrR : r < R),
      let hR := (mul_pos hr₀ (Real.exp_pos s)).trans hrR
      let hT := mul_pos hα (sq_pos_of_pos hR)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s)))
      let τ := cutoffTime r₀ s
      let V := ordinaryEffectivePath hm r₀ U s
      let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
      let H := cutoffHeatLog m hr₀ s
      let b := physicalArityFullMass P ht V 2
      let db := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr₀ hT U x s
      let j := physicalMarkedClockMass P (r₀ := r₀) hm U s
      let dj := physicalMarkedClockMassDerivative P hm hr₀ U s
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => J ω*H*V ω))
        ((a+·) ∘ x) = physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => J ω*H*V ω)) x) →
      (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => V ω*H*J ω))
        ((a+·) ∘ x) = physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 0 (fun ω => V ω*H*J ω)) x) →
      (∀ a x, physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 1 (fun ω => V ω*H*V ω))
        ((a+·) ∘ x) = physicalHeatCumulant P ht (Function.update (![J,V] : Fin 2 → _) 1 (fun ω => V ω*H*V ω)) x) →
      scaledCumulantNorm (-2) R (physicalMarkedMixedClockDefectSource P hm hr₀ hT U s) ≤
        C*(r/R)^2*(scaledCumulantNorm (-2) r
            (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J H τ b j)+
          (m*r^2*‖b‖*‖j‖+‖db‖*‖j‖+‖b‖*‖dj‖)) := by
  obtain ⟨A,hA,hTrans⟩ := exists_physicalMarkedMixedRemainder_scaleTransport hα
  obtain ⟨B,hB,hExtra⟩ := exists_physicalMarkedDefect_extraSources_norm_le hα
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r₀ s R M hm hr₀ hM U r hrR hR hT ht τ V J H b db j dj hV hJ hVb hJb hS₀ hS₁ hS₂
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos s)
  have hτ : τ = r^2 := cutoffTime_eq_logRadius_sq r₀ s
  let E := physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P hT V J H (r^2) b j
  let N := scaledCumulantNorm (-2) r (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J H τ b j)
  let X := m*r^2*‖b‖*‖j‖+‖db‖*‖j‖+‖b‖*‖dj‖
  have hN : 0 ≤ N := scaledCumulantNorm_nonneg hr _ _
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hratio : 0 ≤ (r/R)^2 := sq_nonneg _
  have hT₀ := hTrans (m := m) P hr hrR hM V J H hV hJ hVb hJb b j hS₀ hS₁ hS₂
  have hT₁ : scaledCumulantNorm (-2) R E ≤ A*(r/R)^2*N := by
    change scaledCumulantNorm (-2) R E ≤ A*(r/R)^2*
      scaledCumulantNorm (-2) r (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J H τ b j)
    rw [hτ]
    exact hT₀
  let Z := Fin 3 → UnitTorus
  let W := physicalMarkedMixedTreeFixedHeat true (α*R^2) (r^2)
  let dW := physicalMarkedMixedTreeFixedHeatDerivative true (α*R^2) (r^2)
  have hdW : Continuous dW := by
    change Continuous (physicalMarkedMixedTreeFixedHeatDerivative true (α*R^2) (r^2))
    rw [← hτ]
    let F (z : ℝ × Z) := physicalMarkedMixedTreeFixedHeatDerivative true (α*R^2) (cutoffTime r₀ z.1) z.2
    let p (z : Z) := (s,z)
    have hF : Continuous F := (physicalMarkedMixedTree_joint_continuous hr₀ hT true).2
    have hp : Continuous p := continuous_const.prodMk continuous_id
    change Continuous (F ∘ p)
    exact hF.comp hp
  have hSrc : Continuous (physicalMarkedMixedSourceAtHeat P hT V J H) := by
    have h₀ := continuous_physicalMarkedMixedInsertion P hT hM V J J V H hV hJ hJ hV hVb hJb hJb hVb 0
    have h₁ := continuous_physicalMarkedMixedInsertion P hT hM V J V J H hV hJ hV hJ hVb hJb hVb hJb 0
    have h₂ := continuous_physicalMarkedMixedInsertion P hT hM V J V V H hV hJ hV hV hVb hJb hVb hVb 1
    exact (h₀.add h₁).add h₂
  have hE : Continuous E := hSrc.sub (continuous_const.mul hdW)
  have hEI : Integrable E := hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : physicalArityFullMass P hT V 2 = b :=
    physicalArityFullMass_two_eq_of_heat P hT ht hM V hV hVb
  have hEq : physicalMarkedMixedClockDefectSource P hm hr₀ hT U s = fun z =>
      E z+((Real.exp (-(m*r^2)):ℂ)-1)*(b*j)*dW z-(db*j+b*dj)*W z := by
    funext z
    change physicalMarkedMixedSourceAtHeat P hT V J H z-
      (physicalArityFullMass P hT V 2*j)*physicalMarkedMixedTreeFixedHeatDerivative true (α*R^2) τ z-
      (db*j+physicalArityFullMass P hT V 2*dj)*physicalMarkedMixedTreeFixedHeat true (α*R^2) τ z = _
    rw [hb,hτ]
    dsimp only [E,W,dW,physicalMarkedMixedGeneratorRemainderAtHeat]
    ring
  rw [hEq]
  refine (hExtra hm.le hr hrR.le true b j db dj E hEI).trans ?_
  change scaledCumulantNorm (-2) R E+B*(r/R)^2*X ≤ C*(r/R)^2*(N+X)
  have h₁ : scaledCumulantNorm (-2) R E ≤ C*(r/R)^2*N :=
    hT₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hratio) hN)
  have h₂ : B*(r/R)^2*X ≤ C*(r/R)^2*X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hratio) hX
  exact (add_le_add h₁ h₂).trans_eq (mul_add (C*(r/R)^2) N X).symm

end FixedMass

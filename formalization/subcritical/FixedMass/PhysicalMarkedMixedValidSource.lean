import FixedMass.PhysicalMarkedMixedRemainderBound
import FixedMass.PhysicalMarkedMixedSourceTransport
import FixedMass.PhysicalMarkedValidStationarity

/-! Weighted drift inequality in the genuine screened Gaussian--Poisson
prefix, expressed in terms of its current-radius marked and ordinary
profiles and zero modes. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedValidSourceFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

def physicalMarkedMixedRemainderBudget {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {t r : ℝ} (ht : 0 < t) (V J : Ω → UnitTorusOperator) : ℝ≥0∞ :=
  let e := torusOperatorMode 1 (0:Grid 4)
  let j := ∫ ω,kernelPair (J ω) e e ∂P
  let Y := ENNReal.ofReal (scaledCumulantNorm 0 r (removeCumulantDiagonal t
    (physicalRelativeCumulant P ht (fun _ : Fin 1 => J) physicalMeanEndpointOrder)))
  let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
    (physicalRelativeCumulant P ht (fun _ : Fin 2 => V) coarseCovarianceOrder)))
  let q := physicalArityProfile P ht V r 8
  let M := physicalMarkedArityProfile P ht V J r 8
  M 3+q 1*M 2+q 2*Y+ENNReal.ofReal ‖j‖*Z

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedMixedValidSource_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε Bclamp : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hCl : 0 ≤ Bclamp)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      {s R M D : ℝ}, 0 ≤ M → 0 ≤ D →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hCl strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) q
      let r := r₀*Real.exp s
      ∀ (hrR : r < R), r ≤ 1 →
      let hT := mul_pos hα (sq_pos_of_pos ((mul_pos hr₀ (Real.exp_pos s)).trans hrR))
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let J (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)
      let b := physicalArityFullMass μ ht V 2
      let j := physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s
      let db := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator μ hm hr₀ hT U.operator x s
      let dj := physicalMarkedClockMassDerivative μ hm hr₀ U.operator s
      (∀ ω, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ s)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      physicalMarkedMixedRemainderBudget μ ht (r := r) V J ≤ ENNReal.ofReal D →
      scaledCumulantNorm (-2) R (physicalMarkedMixedClockDefectSource μ hm hr₀ hT U.operator s) ≤
        B*(r/R)^2*(D+(m*r^2*‖b‖*‖j‖+‖db‖*‖j‖+‖b‖*‖dj‖)) := by
  obtain ⟨C,hC,hCurrent⟩ := exists_physicalMarkedMixedRemainder_sameHeat_norm_le hα hα'
  obtain ⟨A,hA,hTrans⟩ := exists_physicalMarkedMixedClockDefectSource_transport hα
  let B := A*max C 1
  have hC₁ : 0 ≤ max C 1 := hC.trans (le_max_left _ _)
  refine ⟨B,mul_nonneg hA hC₁,?_⟩
  intro Ω _ P _ φ W m r₀ ε Bclamp hm hr₀ hε hCl strength counterterm L n q s R M D hM hD
    μ U r hrR hr₁ hT ht V J b j db dj hI hVb hJb hBudget
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let X := Ω × (Fin n → UnitTorusCandidate)
  let τ := cutoffTime r₀ s
  let hτ := cutoffTime_pos hr₀ s
  let K := cutoffGreen m τ hm hτ
  let H := cutoffHeatLog m hr₀ s
  let F (ω : X) (mark : Bool) := markedEffectiveChoice K (U.operator ω) mark
  have hK : cutoffGreenLog m hm r₀ s = K := cutoffGreenPath_of_pos hm hτ
  have hF (mark : Bool) (ω : X) : F ω mark = if mark then J ω else V ω := by
    cases mark <;> simp only [F,markedEffectiveChoice,Bool.false_eq_true,if_false,if_true,J,V,ordinaryEffectivePath,hK]
  have hVm (f : UnitTorusL2) : Measurable (fun ω => V ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr₀ U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable hI f
  have hJm (f : UnitTorusL2) : Measurable (fun ω => J ω f) := by
    change Measurable (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω) f)
    rw [hK]
    exact (U.measurable_effectiveAction m τ hm hτ f).snd.fst
  have hSta {I : Type} [Fintype I] (choice : I → Bool) (a : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun i ω => if choice i then J ω else V ω) ((a+·) ∘ x) =
        physicalHeatCumulant μ ht (fun i ω => if choice i then J ω else V ω) x := by
    simp only [← hF]
    exact physicalMarkedValid_slots_translate hm hτ ht hε hCl φ W strength counterterm L q choice a x
  have hStaJ (a : UnitTorus) (z : UnitTorus × UnitTorus) :
      (∫ ω,physicalHeatSmoothedKernel ht (J ω) (a+z.1,a+z.2) ∂μ) =
        ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂μ := by
    have h := physicalMarkedValid_mean_translate hm hτ ht hε hCl φ W strength counterterm L q true a z
    change (∫ ω,physicalHeatSmoothedKernel ht (F ω true) (a+z.1,a+z.2) ∂μ) =
      ∫ ω,physicalHeatSmoothedKernel ht (F ω true) z ∂μ at h
    simpa only [hF,if_true] using h
  have hStaM {I : Type} [Fintype I] (i : I) (a : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (physicalOneMarkedSlots V J i) ((a+·) ∘ x) =
        physicalHeatCumulant μ ht (physicalOneMarkedSlots V J i) x := by
    have hSlots : (fun (j : I) (ω : X) => if decide (j=i) then J ω else V ω) =
        physicalOneMarkedSlots V J i := by
      funext j ω
      by_cases hj : j=i <;> simp [physicalOneMarkedSlots,hj]
    have hh := hSta (fun j => decide (j=i)) a x
    rw [hSlots] at hh
    exact hh
  have hCurrent₀ := hCurrent μ hr₀ (m := m) (s := s) hm.le hM V J hr₁ hVm hJm hVb hJb
    (fun a x => by simpa only [Bool.false_eq_true,if_false] using hSta (fun _ => false) a x)
    (fun a x => by simpa only [if_true] using hSta (fun _ => true) a x)
    (fun i a x => hStaM i a x) hStaJ
  let E := physicalMarkedMixedGeneratorRemainderAtHeat (m := m) μ ht V J H τ b j
  have hCurrent₁ : ENNReal.ofReal (scaledCumulantNorm (-2) r E) ≤
      ENNReal.ofReal C*physicalMarkedMixedRemainderBudget μ ht (r := r) V J := hCurrent₀
  have hCurrent₂ : scaledCumulantNorm (-2) r E ≤ C*D := by
    have h := hCurrent₁.trans (mul_le_mul_left' hBudget (ENNReal.ofReal C))
    rw [← ENNReal.ofReal_mul hC] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hD)).mp h
  have hGen (left right : Bool) (i : Fin 2) (a : UnitTorus) (x : Fin 2 × Bool → UnitTorus) :
      let G := Function.update (![J,V] : Fin 2 → _) i
        (fun ω => (if left then J ω else V ω)*H*(if right then J ω else V ω))
      physicalHeatCumulant μ ht G ((a+·) ∘ x) = physicalHeatCumulant μ ht G x := by
    intro G
    have h := physicalMarkedValid_clockInsertion_translate hm hr₀ ht hε hCl φ W strength counterterm L q
      s (fun j : Fin 2 => decide (j=0)) left right i a x
    let K₀ := cutoffGreenLog m hm r₀ s
    let G₀ := physicalMixedMarkedGeneratorSlots K₀ H U.operator (fun j : Fin 2 => decide (j=0)) left right i
    have hEq : G₀ = G := by
      have hOne (mark : Bool) (ω : X) : markedEffectiveChoice K₀ (U.operator ω) mark =
          if mark then J ω else V ω := by cases mark <;> rfl
      have hBase : (fun j ω => markedEffectiveChoice K₀ (U.operator ω) (decide (j=0))) = (![J,V] : Fin 2 → _) := by
        funext j ω
        rw [hOne]
        fin_cases j
        · change (if decide ((0:Fin 2)=0) then J ω else V ω) = J ω
          simp only [decide_true,if_true]
        · change (if decide ((1:Fin 2)=0) then J ω else V ω) = V ω
          have hNe : (1:Fin 2) ≠ 0 := by norm_num
          simp only [hNe,decide_false,Bool.false_eq_true,if_false]
      dsimp only [G₀,physicalMixedMarkedGeneratorSlots,G]
      rw [hBase]
      simp only [hOne]
    change physicalHeatCumulant μ ht G₀ ((a+·) ∘ x) = physicalHeatCumulant μ ht G₀ x at h
    rw [hEq] at h
    exact h
  have hRadius : cutoffTime r₀ s = r^2 := cutoffTime_eq_logRadius_sq r₀ s
  let ht₀ := mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s)))
  have hHeat {I : Type} [Fintype I] (A : I → X → UnitTorusOperator) :
      physicalHeatCumulant μ ht₀ A = physicalHeatCumulant μ ht A :=
    physicalHeatCumulant_eq_of_time_eq μ ht₀ ht (congrArg (α*·) hRadius.symm) A
  have hTrans₀ := hTrans μ hm hr₀ hM U.operator hrR hVm hJm hVb hJb
    (fun a x => by simpa only [hHeat] using (show _ from hGen true false 0 a x))
    (fun a x => by simpa only [hHeat] using (show _ from hGen false true 0 a x))
    (fun a x => by simpa only [hHeat] using (show _ from hGen false false 1 a x))
  let Y := m*r^2*‖b‖*‖j‖+‖db‖*‖j‖+‖b‖*‖dj‖
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hHeatE {u v : ℝ} (hu : 0 < α*u) (hv : 0 < α*v) (h : u=v) :
      physicalMarkedMixedGeneratorRemainderAtHeat (m := m) μ hu V J H τ (physicalArityFullMass μ hu V 2) j =
        physicalMarkedMixedGeneratorRemainderAtHeat (m := m) μ hv V J H τ (physicalArityFullMass μ hv V 2) j := by
    subst v
    rfl
  have hTrans₁ : scaledCumulantNorm (-2) R (physicalMarkedMixedClockDefectSource μ hm hr₀ hT U.operator s) ≤
      A*(r/R)^2*(scaledCumulantNorm (-2) r E+Y) := by
    change scaledCumulantNorm (-2) R (physicalMarkedMixedClockDefectSource μ hm hr₀ hT U.operator s) ≤
      A*(r/R)^2*(scaledCumulantNorm (-2) r (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) μ ht₀
        V J H τ (physicalArityFullMass μ ht₀ V 2) j)+
        (m*r^2*‖physicalArityFullMass μ ht₀ V 2‖*‖j‖+‖db‖*‖j‖+‖physicalArityFullMass μ ht₀ V 2‖*‖dj‖)) at hTrans₀
    have hMass := physicalArityFullMass_two_eq_of_heat μ ht₀ ht hM V hVm hVb
    rw [hHeatE ht₀ ht hRadius.symm,hMass] at hTrans₀
    exact hTrans₀
  refine hTrans₁.trans ?_
  have hh : scaledCumulantNorm (-2) r E+Y ≤ max C 1*(D+Y) := by
    rw [mul_add]
    exact add_le_add (hCurrent₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD))
      ((one_mul Y).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hY))
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hA (sq_nonneg _))).trans_eq (by dsimp only [B]; ring)

end FixedMass

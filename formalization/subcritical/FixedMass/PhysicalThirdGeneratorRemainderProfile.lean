import FixedMass.PhysicalThirdGeneratorRemainderNorm

/-! Weighted relative-profile form of the actual one-clock
third-generator error bound. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) thirdRemainderProfileFinDecEq : DecidableEq (Fin 3) := Classical.decEq _

set_option maxHeartbeats 1300000 in
theorem physicalThirdGeneratorRemainder_regular {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hB : ∀ ω, ‖V ω‖ ≤ M) (K : UnitTorus → ℂ) (hK : Continuous K)
    (hS : ∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : J ↦ V) x) :
    Continuous (physicalThirdGeneratorRemainder P ht V K) ∧
      ∀ a x, physicalThirdGeneratorRemainder P ht V K ((a+·) ∘ x) =
        physicalThirdGeneratorRemainder P ht V K x := by
  let b := physicalArityFullMass P ht V 2
  let U (q : Fin 3) := endpointUpwardSource (physicalUpwardDaughter P ht V q) K
  let B (q : Fin 3) (S : WilsonEndpointSplit q) := physicalThirdBinaryTerm P ht V K q S
  let D (q : Fin 3) (S : WilsonEndpointSplit q) := physicalThirdDiagonalTerm t K b q S
  let X := Fin 3 × Bool → UnitTorus
  have hVc {I : Type} [Fintype I] : Continuous (physicalHeatCumulant P ht (fun _ : I ↦ V)) :=
    continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ ↦ hV) (fun _ ↦ hB)
  have hDc {I : Type} [Fintype I] (o : Bool) : Continuous (physicalBinaryDaughter (J := I) P ht V o) :=
    hVc.comp (continuous_pi fun j ↦ continuous_apply (binaryDaughterEndpointEquiv o j))
  have hDs {I : Type} [Fintype I] (o : Bool) (a : UnitTorus) (x : Option (Option (I × Bool)) → UnitTorus) :
      physicalBinaryDaughter P ht V o ((a+·) ∘ x) = physicalBinaryDaughter P ht V o x :=
    hS a (x ∘ binaryDaughterEndpointEquiv o)
  have hU (q : Fin 3) : Continuous (U q) := endpointUpwardSource_continuous4 _ _ (hVc.comp
    (continuous_pi fun j ↦ continuous_apply (upwardEndpointEquiv q j))) hK
  have hU' (q : Fin 3) (a : UnitTorus) (x : X) : U q ((a+·) ∘ x) = U q x :=
    endpointUpwardSource_stationary _ _ (fun v z ↦ hS v (z ∘ upwardEndpointEquiv q)) a x
  have hB (q : Fin 3) (S : WilsonEndpointSplit q) : Continuous (B q S) :=
    (endpointBinarySource_continuous4 _ _ K (hDc false) (hDc true) hK).comp
      (continuous_pi fun j ↦ continuous_apply (binaryExteriorEquiv q (Finset.mem_powerset.mp S.2) j))
  have hB' (q : Fin 3) (S : WilsonEndpointSplit q) (a : UnitTorus) (x : X) :
      B q S ((a+·) ∘ x) = B q S x :=
    endpointBinarySource_stationary _ _ K (hDs false) (hDs true) a
      (x ∘ binaryExteriorEquiv q (Finset.mem_powerset.mp S.2))
  have hD (q : Fin 3) (S : WilsonEndpointSplit q) : Continuous (D q S) := by
    change Continuous (fun x : X ↦ physicalThirdDiagonalTerm t K b q S x)
    by_cases hCard : S.1.card = 1
    · simp only [physicalThirdDiagonalTerm,if_pos hCard]
      exact (endpointBinarySource_continuous4 _ _ K (continuous_const.mul (wilsonFullHeatDiagonal_continuous ht))
        (continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)) hK).comp
          (continuous_pi fun j ↦ continuous_apply (binaryExteriorEquiv q (Finset.mem_powerset.mp S.2) j))
    · simp only [physicalThirdDiagonalTerm,if_neg hCard]
      exact continuous_const
  have hD' (q : Fin 3) (S : WilsonEndpointSplit q) (a : UnitTorus) (x : X) :
      D q S ((a+·) ∘ x) = D q S x := by
    by_cases hCard : S.1.card = 1
    · simp only [D,physicalThirdDiagonalTerm,if_pos hCard]
      exact endpointBinarySource_stationary _ _ K
        (fun v z ↦ congrArg (b*·) (wilsonFullHeatDiagonal_stationary t v z))
        (fun v z ↦ congrArg (b*·) (wilsonFullHeatDiagonal_stationary t v z)) a _
    · simp only [D,physicalThirdDiagonalTerm,if_neg hCard]
  constructor
  · exact continuous_finset_sum _ fun q _ ↦ (hU q).add
      (continuous_finset_sum _ fun S _ ↦ (hB q S).sub (hD q S))
  · intro a x
    change (∑ q : Fin 3, (U q ((a+·) ∘ x)+∑ S : WilsonEndpointSplit q,
      (B q S ((a+·) ∘ x)-D q S ((a+·) ∘ x)))) =
        ∑ q : Fin 3, (U q x+∑ S : WilsonEndpointSplit q,(B q S x-D q S x))
    simp only [hU',hB',hD']

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdGenerator_relativeRemainder_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ M : ℝ}, 0 ≤ m → ∀ (hr₀ : 0 < r₀) (s : ℝ), 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let r := Real.exp s*r₀
      let t := α*cutoffTime r₀ s
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let Q := physicalArityProfile P ht V r 8
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)))
      let b := physicalArityFullMass P ht V 2
      let F (z : Fin 5 → UnitTorus) := ∑ q : Fin 3,
        physicalRelativeCumulant P ht (ordinaryGeneratorSlots V (cutoffHeatLog m hr₀ s) q)
          taggedThirdCompleteEndpointOrder4.symm z
      r ≤ 1 →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      ENNReal.ofReal (ordinaryCumulantNorm 3 r (fun z ↦ F z -
        (Real.exp (-(m*r^2)) : ℂ)*b^2*physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s) z)) ≤
      ENNReal.ofReal C * (Q 4 + Q 1*Q 3 + Z*(2*Q 2+Z)) := by
  obtain ⟨C,hC,h⟩ := exists_physicalThirdGeneratorRemainder_norm_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r₀ M hm hr₀ s hM V hV hB r t ht Q Z b F hr₁ hS
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hα₁ : α < 1 / 2 := by linarith
  let K := physicalResidualConnector m α (cutoffTime r₀ s)
  let R := physicalThirdGeneratorRemainder P ht V K
  let e := taggedThirdCompleteEndpointOrder4.symm
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα₁ (cutoffTime_pos hr₀ s))))
  obtain ⟨hR,hRS⟩ := physicalThirdGeneratorRemainder_regular P ht hM V hV hB K hK hS
  have hEq (z : Fin 5 → UnitTorus) : F z -
      (Real.exp (-(m*r^2)) : ℂ)*b^2*physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s) z =
      R (Fin.cons 0 z ∘ e) := by
    have hh := physicalThirdGenerator_eq_principal_add_remainder (m := m) P hr₀ hα hα₁ hM s V hV hB z
    change F z = _ + R (Fin.cons 0 z ∘ e) at hh
    rw [hh]
    abel
  simp_rw [hEq]
  have hec : Continuous (fun z : Fin 5 → UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ e) := by
    apply continuous_pi
    intro j
    change Continuous (fun z : Fin 5 → UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e j))
    cases e j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ k => simp only [Fin.cons_succ]; exact continuous_apply k
  change Continuous R at hR
  have hI : Integrable (fun z : Fin 5 → UnitTorus ↦ uvScaledExteriorWeight r 8 z * ‖R (Fin.cons 0 z ∘ e)‖) :=
    ((uvScaledExteriorWeight_continuous r 8 1).mul (hR.comp hec).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← stationaryOrdinaryProfile_anchoredNorm_eq hr 3 e R hR.measurable hRS hI]
  have hh := h P hm hr hr₁ hM V hV hB
  have hτ : cutoffTime r₀ s = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  let ta := mul_pos hα (sq_pos_of_pos hr)
  have hS' {J : Type} [Fintype J] (a : UnitTorus) (x : J × Bool → UnitTorus) :
      physicalHeatCumulant P ta (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ta (fun _ : J ↦ V) x := by
    rw [physicalHeatCumulant_eq_of_time_eq P ta ht (congrArg (α*·) hτ.symm)]
    exact hS a x
  let bound (τ : ℝ) (hτ : 0 < τ) :=
    let hτ' := mul_pos hα hτ
    let q := physicalArityProfile P hτ' V r 8
    let z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*τ)
      (physicalRelativeCumulant P hτ' (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)))
    aritySpatialScale r 3 * endpointAnchoredNorm r 8
      (physicalThirdGeneratorRemainder P hτ' V (physicalResidualConnector m α τ)) ≤
      ENNReal.ofReal C * (q 4+q 1*q 3+z*(2*q 2+z))
  have hb : bound (r^2) (sq_pos_of_pos hr) := hh hS'
  have he {u v : ℝ} (h : u = v) (hu : 0 < u) (hv : 0 < v) : bound u hu = bound v hv := by
    subst v
    rfl
  exact Eq.mp (he hτ.symm (sq_pos_of_pos hr) (cutoffTime_pos hr₀ s)) hb

end FixedMass

import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalGeneratorSourceProfile
import FixedMass.PhysicalProjectedGeneratorTransport
import FixedMass.PhysicalCumulantClock

/-! Quadratic projected transport of the actual ordinary generator,
using the translation and reflection symmetries of its physical law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalValidProjectedGeneratorUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
theorem exists_validOrdinaryProjectedGenerator_le {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
      (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
      {s T d D : ℝ} (hsT : s < T) (hd : 0 < d) (hD : 0 ≤ D),
      let μ := physicalScreeningProductLaw P L Q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) Q
      let r := Real.exp s*r₀
      let R := Real.exp T*r₀
      let ta := mul_pos hα (cutoffTime_pos hr₀ s)
      let tb := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos T) hr₀))
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let q := physicalArityProfile μ ta V r 8
      let G (x : Fin (2*k-1) → UnitTorus) := physicalFrozenCumulantGenerator μ hm hr₀ tb U.operator
        (Fin.cons 0 x ∘ e) s
      r ≤ 1 →
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U.operator ω * cutoffGreenLog m hm r₀ u)) →
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U.operator u ω‖ ≤ D) →
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr₀ u‖ ≤ D) →
      ENNReal.ofReal (ordinaryCumulantNorm k R (removeCumulantDiagonal (α*R^2) G)) ≤
        ENNReal.ofReal (C*Real.exp (-2*(T-s))*(Real.exp (T-s))^(4-2*(k : ℤ))) *
          ∑ i : Fin k, ordinaryHierarchySlotSource i q := by
  obtain ⟨A,hA,hT⟩ := physicalGenerator_projected_scaleTransport hα (2*k-1)
  obtain ⟨K,hK,hSource⟩ := exists_generatorSlot_relative_hierarchy_bound hα hα₁ k e
  refine ⟨A*K,mul_nonneg hA hK,?_⟩
  intro Ω _ P _ φ W m r₀ ε B hm hr₀ hε hB strength counterterm L n Q s T d D hsT hd hD
    μ U r R ta tb V q G hr₁ hUnit hVb hHeat
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hRr : r < R := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hsT) hr₀
  have hs : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  let H := cutoffHeatLog m hr₀ s
  let J (i : Fin k) := ordinaryGeneratorSlots V H i
  have hv (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr₀ U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable (hUnit s hs) f
  let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
  let Uraw := physicalScreeningOnProduct m hm U₀ Q
  let Vraw (ω : Ω × (Fin n → UnitTorusCandidate)) :=
    effectivePotential (cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)) (Uraw.operator ω)
  have hEff : V = Vraw ∘ validScreeningSample := by
    change ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U₀ Q).operator s = _
    rw [ordinaryEffectivePath_physicalScreeningValidOnProduct]
    congr 1
    have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s) :=
      cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)
    unfold ordinaryEffectivePath
    rw [hK]
  have hS {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant μ ta (fun _ : I ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant μ ta (fun _ : I ↦ V) x := by
    rw [hEff,physicalHeatCumulant_comp_validScreeningSample P L Q ta (fun _ : I ↦ Vraw)]
    exact physicalEffectiveCumulant_translate ta φ W m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
      hB hε strength counterterm L Q (fun _ : I ↦ false) x a
  have hSJ {t' : ℝ} (ht' : 0 < t') (i : Fin k) (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ ht' (J i) ((a+·) ∘ x) = physicalHeatCumulant μ ht' (J i) x := by
    dsimp only [J]
    rw [hEff,physicalHeatCumulant_validGeneratorSlots P L Q ht' Vraw H i]
    exact physicalOrdinaryGeneratorSlots_translate hm (cutoffTime_pos hr₀ s) ht' hε hB φ W
      strength counterterm L Q a H (torusTranslateOperator_cutoffHeatLog a hr₀ s) i x
  let F (z : Fin (2*k-1) → UnitTorus) := ∑ i, physicalRelativeCumulant μ ta (J i) e z
  have hF (z : Fin (2*k-1) → UnitTorus) : F z =
      physicalFrozenCumulantGenerator μ hm hr₀ ta U.operator (Fin.cons 0 z ∘ e) s :=
    (physicalFrozenCumulantGenerator_eq_sum_generatorSlots μ hm hr₀ ta U.operator (Fin.cons 0 z ∘ e) s).symm
  have hEven (z : Fin (2*k-1) → UnitTorus) : F (-z) = F z := by
    rw [hF,hF]
    have hCoord : Fin.cons 0 (-z) ∘ e = Neg.neg ∘ (Fin.cons 0 z ∘ e) := by
      funext i
      change Fin.cons (α := fun _ ↦ UnitTorus) 0 (-z) (e i) =
        -(Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e i))
      cases h : e i using Fin.cases with
      | zero => simp
      | succ j => simp
    rw [hCoord]
    exact physicalFrozenCumulantGenerator_valid_reflect hm hr₀ ta hd hD hε hB φ W strength counterterm L Q _ hUnit hVb hHeat
  let tₐ := mul_pos hα (sq_pos_of_pos hr)
  have he (i : Fin k) : physicalHeatCumulant μ tₐ (J i) = physicalHeatCumulant μ ta (J i) :=
    physicalHeatCumulant_eq_of_time_eq μ tₐ ta (congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ s).symm) (J i)
  have hRel (i : Fin k) : physicalRelativeCumulant μ tₐ (J i) e = physicalRelativeCumulant μ ta (J i) e :=
    congrArg (fun F ↦ fun x ↦ F (Fin.cons 0 x ∘ e)) (he i)
  have hG : G = fun z ↦ ∑ i, physicalRelativeCumulant μ tb (J i) e z := funext fun z ↦
    physicalFrozenCumulantGenerator_eq_sum_generatorSlots μ hm hr₀ tb U.operator (Fin.cons 0 z ∘ e) s
  have hTransport := @hT _ (Fin k) _ _ μ _ r R D hr hRr hD e (4-2*(k : ℤ)) V H hv (hVb s hs)
    (fun i a x ↦ by
      change physicalHeatCumulant μ tₐ (J i) ((a+·) ∘ x) = physicalHeatCumulant μ tₐ (J i) x
      rw [he]
      exact hSJ ta i a x)
    (fun z ↦ by
      change (∑ i, physicalRelativeCumulant μ tₐ (J i) e (-z)) =
        ∑ i, physicalRelativeCumulant μ tₐ (J i) e z
      simp_rw [hRel]
      exact hEven z)
  have hSource' := @hSource (Ω × (Fin n → UnitTorusCandidate)) _ μ _ m r₀ D hm.le hr₀ s hr₁ hD
    V hv (hVb s hs) hS (hSJ ta)
  have hB (z : Fin (2*k-1) → UnitTorus) : (∑ i, physicalRelativeCumulant μ tₐ (J i) e z) = F z := by
    simp_rw [hRel]
    rfl
  change ordinaryCumulantNorm k R (removeCumulantDiagonal (α*R^2) (fun z ↦ ∑ i,
      physicalRelativeCumulant μ tb (J i) e z)) ≤
    (A*(r/R)^2)*(R/r)^(4-2*(k : ℤ))*ordinaryCumulantNorm k r
      (fun z ↦ ∑ i, physicalRelativeCumulant μ tₐ (J i) e z) at hTransport
  rw [← hG,funext hB,clockRadius_div hr₀ T s,clockRadius_div hr₀ s T] at hTransport
  have hClock : (Real.exp (s-T))^2 = Real.exp (-2*(T-s)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hClock] at hTransport
  let w := A*Real.exp (-2*(T-s))*(Real.exp (T-s))^(4-2*(k : ℤ))
  have hw : 0 ≤ w := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (zpow_nonneg (Real.exp_pos _).le _)
  have hh := ENNReal.ofReal_le_ofReal hTransport
  rw [ENNReal.ofReal_mul hw] at hh
  refine hh.trans ((mul_le_mul_left' hSource' _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul hw]
  congr 2
  dsimp only [w]
  ring

end FixedMass



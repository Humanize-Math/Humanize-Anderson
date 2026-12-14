import FixedMass.PhysicalMarkedInitialProjection
import FixedMass.PhysicalMarkedMeanShape
import FixedMass.PhysicalCumulantTransport
import FixedMass.PhysicalMarkedClockInitial
import FixedMass.PhysicalMarkedValidStationarity

/-! Projected marked startup bound at an arbitrary observation point
of the genuine logarithmic clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedMeanInitialClockUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem UnitTorusMollifier.exists_physicalMarkedMean_initialClock_le (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm L : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 2*((1+α)*(c*ε)^2) ≤ 1 →
      ∀ {R : ℝ} (hR : c*ε ≤ R) (q : Fin 0 → ScreeningRadius),
      let r := c*ε
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ q
      let μ := physicalScreeningProductLaw P L q
      let hT := mul_pos hα (sq_pos_of_pos ((mul_pos hc hε).trans_le hR))
      let J (ω) := effectiveMarked (cutoffGreenLog m hm r 0) (U.operator ω)
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*R^2)
        (physicalRelativeCumulant μ hT (fun _ : Fin 1 => J) physicalMeanEndpointOrder)) ≤
        B₀*(r/R)^2*((coupling strength ε+r^2*|counterterm|)^2+r^2*|counterterm|) := by
  obtain ⟨A,hA,hInit⟩ := φ.exists_initialMarkedMean_remove_diagonal_le hm hδ hδsmall hα hc
  obtain ⟨D,hD,hTransport⟩ := physicalRelativeCumulant_projected_scaleTransport_uniform hα 1
  let D₀ := max 1 D
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans (le_max_left _ _)
  refine ⟨D₀*A,mul_nonneg hD₀ hA,?_⟩
  intro Ω _ P _ W B ε strength C L hB hε hStr hε₁ hClear hSize hTerm hr₁ hπ hTime R hR q r U₀ U μ hT J
  have hr : 0 < r := mul_pos hc hε
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let J₀ (ω : Ω) := effectiveMarked K (U₀.operator ω)
  let V (_ : Fin 1) := J₀
  let σ : Ω × (Fin 0 → UnitTorusCandidate) → Ω := Prod.fst
  have hσ : MeasurePreserving σ μ P := measurePreserving_physicalScreeningProductLaw_fst P L q
  have hLog : cutoffGreenLog m hm r 0 = K := by
    rw [cutoffGreenLog,cutoffTime_eq_logRadius_sq,Real.exp_zero,mul_one,cutoffGreenPath_of_pos hm (sq_pos_of_pos hr)]
  have hJ₀ (f : UnitTorusL2) : Measurable (fun ω => J₀ ω f) :=
    (U₀.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst
  have hU (ω) : J ω = J₀ (σ (validScreeningSample ω)) := by
    change effectiveMarked (cutoffGreenLog m hm r 0) ((physicalScreeningValidOnProduct hm U₀ q).operator ω) = _
    rw [hLog,physicalScreeningValidOnProduct_operator,physicalScreeningOnProduct_empty_operator]
  let e := physicalMeanEndpointOrder
  have hLift {t : ℝ} (ht' : 0 < t) : physicalRelativeCumulant μ ht' (fun _ : Fin 1 => J) e =
      physicalRelativeCumulant P ht' V e := by
    funext x
    let F (i : Fin 1) := V i ∘ σ
    have hF : (fun _ : Fin 1 => J) = fun i => F i ∘ validScreeningSample := by
      funext i ω
      exact hU ω
    rw [hF]
    exact congrFun ((physicalHeatCumulant_comp_validScreeningSample P L q ht' F).trans
      (funext (physicalHeatCumulant_comp_measurePreserving hσ ht' V (fun _ => hJ₀)))) (Fin.cons 0 x ∘ e)
  rw [hLift hT]
  have hSize₀ : ∀ ω, physicalScreeningGapAt m hm hr (3*δ) (U₀.operator ω) := by
    intro ω
    change physicalScreeningGapAt m hm hr (3*δ) ((clampedScreeningInitial hB strength ε C (φ.sample W ε)
      (φ.measurable_sample W ε)).operator ω)
    rw [clampedScreeningInitial_operator_eq]
    exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  let v := 3*δ/r^2
  have hv : 0 < v := div_pos (by positivity) (sq_pos_of_pos hr)
  let M := (1+U₀.bound*v⁻¹)^2
  have hM : 0 ≤ M := sq_nonneg _
  have hBnd (ω : Ω) : ‖J₀ ω‖ ≤ M := by
    have hh := (effective_fields_norm_le hm (pow_pos hr 2) hv (U₀.operator ω)
      (U₀.operator_inner_symmetric ω) (hSize₀ ω)).2
    exact hh.trans (pow_le_pow_left₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_right
      (U₀.operator_norm_le ω) (inv_nonneg.mpr hv.le)) _) 2)
  have hS (y : UnitTorus) (x : Fin 1 × Bool → UnitTorus) :
      physicalHeatCumulant P ht V ((y+·) ∘ x) = physicalHeatCumulant P ht V x := by
    let F (_ : Fin 1) := J
    have hF : F = fun i => (V i ∘ σ) ∘ validScreeningSample := by funext i ω; exact hU ω
    have hQ : physicalHeatCumulant μ ht F = physicalHeatCumulant P ht V := by
      rw [hF]
      exact (physicalHeatCumulant_comp_validScreeningSample P L q ht (fun i => V i ∘ σ)).trans
        (funext (physicalHeatCumulant_comp_measurePreserving hσ ht V (fun _ => hJ₀)))
    rw [← hQ]
    have hh := physicalMarkedValid_slots_translate hm (pow_pos hr 2) ht hε hB φ W strength C L q
      (fun _ : Fin 1 => true) y x
    have hK : J = fun ω => effectiveMarked K (U.operator ω) := by
      funext ω
      change effectiveMarked (cutoffGreenLog m hm r 0) (U.operator ω) = _
      rw [hLog]
    simpa only [F,hK,markedEffectiveChoice,if_true] using hh
  have hEven (x : Fin 1 → UnitTorus) : physicalRelativeCumulant P ht V e (-x) =
      physicalRelativeCumulant P ht V e x := by
    let A (_ : Fin 1) := J₀ ∘ σ
    have hQ : physicalHeatCumulant μ ht A = physicalHeatCumulant P ht V :=
      funext (physicalHeatCumulant_comp_measurePreserving hσ ht V (fun _ => hJ₀))
    have hA : A = fun (_ : Fin 1) ω => effectiveMarked K ((physicalScreeningOnProduct m hm U₀ q).operator ω) := by
      funext i ω
      change effectiveMarked K (U₀.operator ω.1) = _
      rw [physicalScreeningOnProduct_empty_operator]
    have hx : Fin.cons (α := fun _ => UnitTorus) 0 (-x) ∘ e = Neg.neg ∘ (Fin.cons 0 x ∘ e) := by
      funext i
      change Fin.cons (α := fun _ => UnitTorus) 0 (-x) (e i) = -(Fin.cons (α := fun _ => UnitTorus) 0 x (e i))
      cases e i using Fin.cases <;> simp only [Fin.cons_zero,neg_zero,Fin.cons_succ,Pi.neg_apply]
    unfold physicalRelativeCumulant
    rw [← hQ,hx,hA]
    exact physicalEffectiveCumulant_reflect ht φ W m (r^2) hm (pow_pos hr 2) hB hε strength C L q
      (fun _ : Fin 1 => true) (Fin.cons 0 x ∘ e)
  let β := (coupling strength ε+r^2*|C|)^2+r^2*|C|
  let X := scaledCumulantNorm 0 r (removeCumulantDiagonal (α*r^2) (physicalRelativeCumulant P ht V e))
  have hX : X ≤ A*β := by
    change scaledCumulantNorm 0 r (removeCumulantDiagonal (α*r^2) (physicalRelativeCumulant P ht V e)) ≤ _
    rw [scaledCumulantNorm_projected_markedMean_eq P ht J₀]
    exact hInit W hB hε hStr hε₁ hClear hSize hTerm hr₁ hπ hTime
  have hX₀ : 0 ≤ X := scaledCumulantNorm_nonneg hr _ _
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  rcases hR.lt_or_eq with hLt | hEq
  · have hOut := hTransport P hr hLt hM V (fun _ => hJ₀) (fun _ => hBnd) e 0 hS hEven
    rw [zpow_zero,mul_one] at hOut
    refine hOut.trans ?_
    calc
      _ ≤ (D*(r/R)^2)*(A*β) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (D₀*(r/R)^2)*(A*β) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (mul_nonneg hA hβ)
      _ = _ := by ring
  · subst R
    rw [div_self hr.ne',one_pow,mul_one]
    exact hX.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA (le_max_left _ _)) hβ)

end FixedMass

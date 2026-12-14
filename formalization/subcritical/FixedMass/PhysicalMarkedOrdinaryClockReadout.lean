import FixedMass.PhysicalArityProfileClockLowComponents
import FixedMass.PhysicalArityClockFixedHeat
import FixedMass.PhysicalArityProfileScalarEnvelope
import FixedMass.PhysicalCovarianceDerivativeUniform

/-! Readouts of the ordinary low arities and the derivative of the
ordinary covariance for the actual mixed evolution. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedOrdinaryClockReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4800000 in
theorem exists_physicalMarkedOrdinaryClock_readouts {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C₁ C₂ D : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp δ : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hCl : 0 ≤ Bclamp) (hδ : 0 < δ)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) {u v s : ℝ},
      let μ := physicalScreeningProductLaw P L q
      let init := clampedScreeningInitial hCl strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm init q
      let raw := physicalScreeningOnProduct m hm init q
      let r (w : ℝ) := r₀*Real.exp w
      let hr (w : ℝ) := mul_pos hr₀ (Real.exp_pos w)
      let ht (w : ℝ) := mul_pos hα (cutoffTime_pos hr₀ w)
      let V := ordinaryEffectivePath hm r₀ U.operator
      let Vraw := ordinaryEffectivePath hm r₀ raw.operator
      let a := (r s)^2*‖physicalArityFullMass μ (ht s) (V s) 1‖
      let b := physicalArityFullMass μ (ht s) (V s) 2
      let Y := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant μ (ht s) (fun _ : Fin 1 => V s) physicalMeanEndpointOrder))
      let Z := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant μ (ht s) (fun _ : Fin 2 => V s) coarseCovarianceOrder))
      let Zraw := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant μ (ht s) (fun _ : Fin 2 => Vraw s) coarseCovarianceOrder))
      let arity := physicalArityProfile μ (ht s) (V s) (r s) 8
      (r v)^2 ≤ 1/2 → (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (hr u) (3*δ) (U.operator ω)) → s ∈ Icc u v →
      a = |physicalNormalizedMean P L m hm r₀ hCl strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        q (unitTorusConstantDomain : UnitTorusL2) (counterterm,s)| ∧
      Zraw = Z ∧ arity 1 ≤ ENNReal.ofReal (C₁*a+Y) ∧ arity 2 ≤ ENNReal.ofReal (C₂*‖b‖+Z) ∧
      ∀ {t : ℝ} (hθ : 0 < t),
        let araw (w : ℝ) := ((r w)^2:ℝ)*physicalArityFullMass μ hθ (Vraw w) 1
        let braw (w : ℝ) := physicalArityFullMass μ hθ (Vraw w) 2
        ‖araw s‖ = a ∧ braw s = b ∧
        ∀ {A B Q₃ : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ Q₃ → a ≤ A → ‖b‖ ≤ B → arity 3 ≤ ENNReal.ofReal Q₃ →
        ‖deriv braw s‖ ≤ D*(Q₃+A*B+(1+m)*B^2) ∧
        ‖∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator μ hm hr₀ hθ U.operator x s‖ ≤
          D*(Q₃+A*B+(1+m)*B^2) := by
  obtain ⟨C₁,C₂,J₁,J₂,hC₁,hC₂,_,_,hLow⟩ := exists_physicalArityProfile_valid_lowComponents hα
  obtain ⟨D,hD,hDb⟩ := exists_physicalCovarianceDerivative_uniform_le hα hα'
  refine ⟨C₁,C₂,D,hC₁,hC₂,hD,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp δ hr₀ hε hCl hδ strength C L n q u v s
    μ init U raw r hr ht V Vraw a b Y Z Zraw arity hHalf hRatio hPost hs
  have hrM : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hGap (ω) : physicalScreeningGapAt m hm (hr s) δ (U.operator ω) :=
    physicalScreeningGapAt_between hm (hr u) (hr s) hδ (hrM hs.1)
      ((pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans hRatio) _ (hPost ω)
  have hτ : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_logRadius_sq _ _
  let ht' := mul_pos hα (sq_pos_of_pos (hr s))
  let V' := effectivePotential (cutoffGreen m (r s^2) hm (pow_pos (hr s) 2)) ∘ U.operator
  have hV : V s = V' := ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator s
  have hTemp {k : ℕ} : physicalHeatCumulant μ (ht s) (fun _ : Fin k => V s) =
      physicalHeatCumulant μ ht' (fun _ : Fin k => V') := by
    rw [hV]
    exact physicalHeatCumulant_eq_of_time_eq μ _ _ (congrArg (α*·) hτ) _
  have haEq : a=(r s)^2*‖physicalArityFullMass μ ht' V' 1‖ := by unfold a physicalArityFullMass; rw [hTemp]
  have hbEq : b=physicalArityFullMass μ ht' V' 2 := by unfold b physicalArityFullMass; rw [hTemp]
  have hYEq : Y=ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*(r s)^2)
      (physicalRelativeCumulant μ ht' (fun _ : Fin 1 => V') physicalMeanEndpointOrder)) := by
    unfold Y physicalRelativeCumulant
    rw [hTemp,hτ]
  have hZEq : Z=ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
      (physicalRelativeCumulant μ ht' (fun _ : Fin 2 => V') coarseCovarianceOrder)) := by
    unfold Z physicalRelativeCumulant
    rw [hTemp,hτ]
  have hAEq (k : ℕ) : arity k=physicalArityProfile μ ht' V' (r s) 8 k := by
    unfold arity physicalArityProfile
    rw [hTemp]
  have hHalfR : (Real.exp v*r₀)^2 ≤ 1/2 := by simpa only [r,mul_comm r₀] using hHalf
  have hRatioR : (Real.exp v*r₀)^2 ≤ (1+δ/2)*(Real.exp u*r₀)^2 := by simpa only [r,mul_comm r₀] using hRatio
  have hPostR (ω) : physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator ω) := by
    simpa only [mul_comm r₀] using hPost ω
  have hOrd := physicalArityFullMass_one_scaled_norm_eq_physicalNormalizedMean_of_entry φ W hm hr₀ hα hδ hCl
    strength C L q hRatioR hPostR hs
  have haNorm : a = |physicalNormalizedMean P L m hm r₀ hCl strength ε (φ.sample W ε)
      (φ.measurable_sample W ε) q (unitTorusConstantDomain : UnitTorusL2) (C,s)| := by
    simpa only [a,r,mul_comm r₀] using hOrd
  have hRaw : V s = Vraw s ∘ validScreeningSample := by
    funext p
    unfold V Vraw ordinaryEffectivePath
    rw [physicalScreeningValidOnProduct_operator]
    rfl
  have hZraw : Zraw = Z := by
    unfold Zraw Z physicalRelativeCumulant
    rw [hRaw,physicalHeatCumulant_comp_validScreeningSample P L q (ht s) (fun _ : Fin 2 => Vraw s)]
    exact congrArg (fun w : ℝ => ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*w)
      (fun z => physicalHeatCumulant μ (ht s) (fun _ : Fin 2 => Vraw s) (Fin.cons 0 z ∘ coarseCovarianceOrder)))) hτ.symm
  have hlo := hLow φ W hm (hr s) hδ hε hCl strength C L q hGap
  refine ⟨haNorm,hZraw,?_,?_,?_⟩
  · rw [hAEq,haEq,hYEq]
    exact hlo.1
  · rw [hAEq,hbEq,hZEq]
    exact hlo.2.1
  · intro θ hθ araw braw
    have hMass := physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ hθ init L q
      hRatioR hPostR s hs
    have haR : ‖araw s‖ = a := by
      change ‖((r s)^2:ℝ)*physicalArityFullMass μ hθ (Vraw s) 1‖ = _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← hMass.1]
    have hbR : braw s=b := hMass.2.symm
    refine ⟨haR,hbR,?_⟩
    intro A B Q₃ hA hB hQ₃ hAs hBs harity
    have hAs' : ‖araw s‖ ≤ A := haR.symm ▸ hAs
    have hBs' : ‖braw s‖ ≤ B := hbR.symm ▸ hBs
    have H := hDb φ W hm hr₀ hε hCl hδ hθ strength C L q hHalfR hRatioR hPostR s hs A B Q₃
      hA hB hQ₃ (by simpa only [araw,r,mul_comm r₀] using hAs') hBs'
      (by simpa only [arity,r,mul_comm r₀] using harity)
    exact H

end FixedMass

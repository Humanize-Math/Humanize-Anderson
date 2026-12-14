import FixedMass.PhysicalThirdDefectTransport
import FixedMass.PhysicalThirdGeneratorRemainderProfile

/-! Transport the actual third-generator defect from the input clock
to a later observation radius with the manuscript's decay factor. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdGenerator_relativeRemainder_atOutput_le {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ M : ℝ}, 0 ≤ m → ∀ (hr₀ : 0 < r₀) {s T : ℝ}, s < T → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let r := Real.exp s*r₀
      let R := Real.exp T*r₀
      let τ := cutoffTime r₀ s
      let t := α*τ
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (cutoffTime_pos hr₀ T)
      let Q := physicalArityProfile P ht V r 8
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)))
      let b := physicalArityFullMass P ht V 2
      let H := cutoffHeatLog m hr₀ s
      let D (z : Fin 5 → UnitTorus) := (∑ q : Fin 3,
        physicalRelativeCumulant P hT (ordinaryGeneratorSlots V H q)
          taggedThirdCompleteEndpointOrder4.symm z) -
        (Real.exp (-(m*r^2)) : ℂ)*b^2*physicalThirdTreeDerivativeAtHeat (α*cutoffTime r₀ T) τ z
      r ≤ 1 →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ (q : Fin 3) a x, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H q) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (ordinaryGeneratorSlots V H q) x) →
      ENNReal.ofReal (ordinaryCumulantNorm 3 R D) ≤
      ENNReal.ofReal (C*Real.exp (-2*(T-s))) * (Q 4 + Q 1*Q 3 + Z*(2*Q 2+Z)) := by
  obtain ⟨A,hA,hLocal⟩ := exists_physicalThirdGenerator_relativeRemainder_le hα hα'
  obtain ⟨B,hB,hTransport⟩ := scaledCumulantNorm_heatTransport (L := 1) (n := 5) hα
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  intro Ω _ P _ m r₀ M hm hr₀ s T hsT hM V hV hVb r R τ t ht hT Q Z b H D hr₁ hS hS'
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hrR : r < R := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hsT) hr₀
  have hτ : τ = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have hτT : cutoffTime r₀ T = R^2 := cutoffTime_eq_clockRadius_sq r₀ T
  let d := α*(R^2-r^2)
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  let c : ℂ := (Real.exp (-(m*r^2)) : ℂ)*b^2
  let e := taggedThirdCompleteEndpointOrder4.symm
  let E (u : ℝ) (hu : 0 < u) (z : Fin 5 → UnitTorus) := (∑ q : Fin 3,
    physicalRelativeCumulant P hu (ordinaryGeneratorSlots V H q) e z) -
      c*physicalThirdTreeDerivativeAtHeat u τ z
  have hSpan : d+t = α*cutoffTime r₀ T := by rw [hτT]; dsimp only [d,t]; rw [hτ]; ring
  have hCongr {u v : ℝ} (h : u = v) (hu : 0 < u) (hv : 0 < v) : E u hu = E v hv := by
    subst v
    rfl
  have hD : compactRelativeSmoothing4 1 d (E t ht) = D :=
    (physicalThirdGeneratorDefect_resmooth P ht hd (cutoffTime_pos hr₀ s) hM V H hV hVb hS' c).trans
      (hCongr hSpan (add_pos hd ht) hT)
  let K := physicalResidualConnector m α τ
  have hα₁ : α < 1 / 2 := by linarith
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα₁ (cutoffTime_pos hr₀ s))))
  have hR := (physicalThirdGeneratorRemainder_regular P ht hM V hV hVb K hK hS).1
  have hE : E t ht = fun z ↦ physicalThirdGeneratorRemainder P ht V K (Fin.cons 0 z ∘ e) := by
    funext z
    have hh := physicalThirdGenerator_eq_principal_add_remainder (m := m) P hr₀ hα hα₁ hM s V hV hVb z
    change (∑ q : Fin 3, physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H q) e z) =
      c*physicalThirdTreeDerivativeAtHeat t τ z+_ at hh
    dsimp only [E]
    rw [hh]
    abel
  have hArg : Continuous (fun z : Fin 5 → UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ e) := by
    apply continuous_pi
    intro j
    change Continuous (fun z : Fin 5 → UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e j))
    cases e j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ k => simp only [Fin.cons_succ]; exact continuous_apply k
  have hEc : Continuous (E t ht) := by
    rw [hE]
    exact hR.comp hArg
  obtain ⟨S,hSBound⟩ := (isCompact_range hEc.norm).bddAbove
  have hT' := hTransport hr hrR (4-2*(3:ℤ)) (E t ht) hEc.measurable (fun z ↦ hSBound (mem_range_self z))
  change ordinaryCumulantNorm 3 R (compactRelativeSmoothing4 1 d (E t ht)) ≤
    B*(R/r)^(4-2*(3:ℤ))*ordinaryCumulantNorm 3 r (E t ht) at hT'
  have hDecay : (R/r)^(4-2*(3:ℤ)) = Real.exp (-2*(T-s)) := by
    rw [clockRadius_div hr₀ s T]
    norm_num only [show (4-2*(3:ℤ)) = -2 by decide,zpow_neg,zpow_ofNat]
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [hD,hDecay] at hT'
  have hc : 0 ≤ B*Real.exp (-2*(T-s)) := mul_nonneg hB (Real.exp_pos _).le
  have hh := (ENNReal.ofReal_le_ofReal hT').trans_eq (ENNReal.ofReal_mul hc)
  have hLoc := hLocal P hm hr₀ s hM V hV hVb hr₁ hS
  change ENNReal.ofReal (ordinaryCumulantNorm 3 r (E t ht)) ≤ _ at hLoc
  refine hh.trans ((mul_le_mul_left' hLoc _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul hc]
  congr 2
  ring

end FixedMass

import FixedMass.PhysicalProjectedOrdinaryValidJump
import FixedMass.PhysicalOrdinaryScheduleCumulant
import FixedMass.ScreeningPhysicalScaleGap

/-! The projected screening jump expressed in log scales for a pair of successive prefixes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalProjectedScheduleValidJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2400000 in
theorem exists_physicalProjectedValidPrefixJump_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c)
    {k : ℕ} (hk : 0 < k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (j : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (t : ℕ → ℝ)
      (hStep : t j ≤ t (j+1)) {T : ℝ}, t (j+1) ≤ T →
      let r (s : ℝ) := Real.exp s*r₀
      let hR (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht := mul_pos hα (sq_pos_of_pos (hR T))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U' (l : ℕ) := physicalScreeningOnProduct m hm U (Q l)
      let raw (l : ℕ) (s : ℝ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm ht U L (Q l) k s
      let S (l : ℕ) := Q (l+1) (Fin.last l)
      r T ≤ 1 →
      Q (j+1) ∘ Fin.castSucc = Q j →
      (S j).radius = r (t (j+1)) →
      (r (t (j+1)))^2 ≤ (1+δ/2)*(r (t j))^2 →
      (∀ ω, physicalScreeningGapAt m hm (hR (t j)) (3*δ) ((U' j).operator (validScreeningSample ω))) →
      (∀ ω, physicalScreeningGapAt m hm (hR (t (j+1))) (3*δ) ((U' (j+1)).operator (validScreeningSample ω))) →
      (2*Real.pi*(S j).radius ≤ 1 ∧ 4*(α*(S j).radius^2) ≤ 1 ∧
        (S j).width = B*(S j).radius ∧ (S j).width ≤ 8 ∧ 0 < (S j).delta ∧
        screeningScheduleInputReach (Q (j+1)) + ε*φ.radius ≤ A*(S j).radius) →
      (physicalScreeningProductLaw P L (Q j))
        {p | screeningEnergy m hm (S j) (U' j) p 0 < 5*(S j).delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      let F (z : Fin (2*k-1) → UnitTorus) := raw j (t (j+1)) (Fin.cons 0 z ∘ e)
      let G (z : Fin (2*k-1) → UnitTorus) := raw (j+1) (t (j+1)) (Fin.cons 0 z ∘ e)
      Integrable F ∧ Integrable G ∧ ordinaryCumulantNorm k (r T) (removeCumulantDiagonal (α*(r T)^2)
        (fun z ↦ G z-F z)) ≤ C*Real.exp ((2-2*(k : ℝ))*(T-t (j+1)))*L⁻¹^N := by
  obtain ⟨C,L₀,hC,hL₀,hJump⟩ := exists_physicalProjectedValidOrdinaryJumpAtOutput_le (P := P)
    hm hδ hα hA hB hc hk e N
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm j Q t hStep T htT
    r hR ht U U' raw S hRT hPrefix hRadius hRatio hPost hPostNext hGeom hRare F G
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  obtain ⟨hπ,hTime,hWidth,hSmall,hΔ,hReach⟩ := hGeom
  have hjT : t (j+1) ≤ T := htT
  have hSR : (S j).radius ≤ r T := (hRadius).le.trans (hMon hjT)
  have hPre (ω : Ω × (Fin j → UnitTorusCandidate)) :
    physicalScreeningGapAt m hm (hR (t (j+1))) δ ((U' j).operator (validScreeningSample ω)) :=
    physicalScreeningGapAt_between hm (hR (t j)) (hR (t (j+1))) hδ (hMon (hStep))
    (hRatio) _ (hPost ω)
  have hpre' (ω : Ω × (Fin j → UnitTorusCandidate)) :
    physicalScreeningGapAt m hm (S j).radius_pos δ ((U' j).operator (validScreeningSample ω)) := by
    have hh := hPre ω
    simpa only [hRadius] using hh
  have hpost' (ω : Ω × (Fin (j+1) → UnitTorusCandidate)) :
    physicalScreeningGapAt m hm (S j).radius_pos δ ((U' (j+1)).operator (validScreeningSample ω)) := by
    have hh := hPostNext ω
    have hcoef : δ / (r (t (j+1)))^2 ≤ (3*δ)/(r (t (j+1)))^2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hsm : physicalScreeningGapAt m hm (hR (t (j+1))) δ ((U' (j+1)).operator (validScreeningSample ω)) :=
    fun u ↦ (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans (hh u)
    simpa only [hRadius] using hsm
  have hBefore : raw j (t (j+1)) = physicalHeatCumulant (physicalScreeningProductLaw P L (Q j)) ht
    (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false) (U' j)) :=
    physicalOrdinaryScheduleCumulant_eq_radius P hm hr₀ ht (S j).radius_pos U L (Q j) k
    (t (j+1)) hRadius.symm
  have hAfter : raw (j+1) (t (j+1)) = physicalHeatCumulant (physicalScreeningProductLaw P L (Q (j+1))) ht
    (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false) (U' (j+1))) :=
    physicalOrdinaryScheduleCumulant_eq_radius P hm hr₀ ht (S j).radius_pos U L (Q (j+1)) k
    (t (j+1)) hRadius.symm
  have hRare' :
    (physicalScreeningProductLaw P L (Q (j+1) ∘ Fin.castSucc))
      {p | screeningEnergy m hm (S j) (physicalScreeningOnProduct m hm U (Q (j+1) ∘ Fin.castSucc)) p 0 <
      5*(S j).delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) := by
    rw [hPrefix]
    exact hRare
  have hPre' : ∀ ω, physicalScreeningGapAt m hm (S j).radius_pos δ
    ((physicalScreeningOnProduct m hm U (Q (j+1) ∘ Fin.castSucc)).operator (validScreeningSample ω)) := by
    rw [hPrefix]
    exact hpre'
  have hInt {j' : ℕ} (Q' : Fin j' → ScreeningRadius)
      (hGap : ∀ ω, physicalScreeningGapAt m hm (S j).radius_pos δ
        ((physicalScreeningOnProduct m hm U Q').operator (validScreeningSample ω))) :
      Integrable (physicalRelativeCumulant (physicalScreeningProductLaw P L Q') ht
        (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false)
          (physicalScreeningOnProduct m hm U Q')) e) := by
    let V := physicalScreeningValidOnProduct hm U Q'
    let R₀ := (S j).radius
    let c₀ := δ/R₀^2
    have hc₀ : 0 < c₀ := div_pos hδ (sq_pos_of_pos (S j).radius_pos)
    let M := V.bound+V.bound^2*c₀⁻¹
    have hM : 0 ≤ M := add_nonneg V.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
    let S₀ := physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false) V
    have hB (i : Fin k) (ω : Ω × (Fin j' → UnitTorusCandidate)) : ‖S₀ i ω‖ ≤ M := by
      have hG : physicalScreeningGapAt m hm (S j).radius_pos δ (V.operator ω) := by
        change physicalScreeningGapAt m hm (S j).radius_pos δ
          ((physicalScreeningValidOnProduct hm U Q').operator ω)
        rw [physicalScreeningValidOnProduct_operator]
        exact hGap ω
      have hh := (effective_fields_norm_le hm (sq_pos_of_pos (S j).radius_pos) hc₀ _
        (V.operator_inner_symmetric ω) hG).1
      exact hh.trans (add_le_add (V.operator_norm_le ω) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (V.operator_norm_le ω) 2) (inv_nonneg.mpr hc₀.le)))
    obtain ⟨hm₀,A',hA'⟩ := physicalRelativeCumulant_measurable_bounded
      (physicalScreeningProductLaw P L Q') ht hM S₀ e
      (fun _ f ↦ measurable_effectivePotential_total_apply V.operator V.bound_nonneg V.operator_norm_le
        V.operator_measurable m (R₀^2) hm (pow_pos (S j).radius_pos 2) f) hB
    have hI : Integrable (physicalRelativeCumulant (physicalScreeningProductLaw P L Q') ht S₀ e) :=
      (integrable_const A').mono' hm₀.aestronglyMeasurable (.of_forall hA')
    have hE : physicalRelativeCumulant (physicalScreeningProductLaw P L Q') ht S₀ e =
        physicalRelativeCumulant (physicalScreeningProductLaw P L Q') ht
          (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false)
            (physicalScreeningOnProduct m hm U Q')) e := by
      funext z
      have hh := physicalHeatCumulant_comp_validScreeningSample P L Q' ht
        (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false)
          (physicalScreeningOnProduct m hm U Q'))
      have hSlots : S₀ = fun i ↦
          (physicalScreenedCumulantOperatorSlots hm (S j).radius_pos (fun _ : Fin k ↦ false)
            (physicalScreeningOnProduct m hm U Q')) i ∘ validScreeningSample := by
        funext i ω
        simp only [S₀,physicalScreenedCumulantOperatorSlots,Function.comp_apply,Bool.false_eq_true,if_false,V,
          physicalScreeningValidOnProduct_operator]
      rw [hSlots]
      exact congrFun hh (Fin.cons 0 z ∘ e)
    exact hE ▸ hI
  dsimp only [F,G]
  rw [hBefore,hAfter]
  refine ⟨hInt (Q j) hpre', hInt (Q (j+1)) hpost', ?_⟩
  have hh := hJump φ W hBclamp hε (hR T) hL strength counterterm (Q (j+1))
    hSR (hSR.trans hRT) hπ hTime hWidth hSmall hΔ hReach hRare' hPre' hpost'
  have hFactor : ((S j).radius/r T)^2*(r T/(S j).radius)^(4-2*(k : ℤ)) =
      Real.exp ((2-2*(k : ℝ))*(T-t (j+1))) := by
    rw [hRadius,clockRadius_div hr₀,clockRadius_div hr₀,← Real.exp_nat_mul,
      ← Real.rpow_intCast,← Real.exp_mul,← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hFactor] at hh
  simpa only [hPrefix] using hh

end FixedMass


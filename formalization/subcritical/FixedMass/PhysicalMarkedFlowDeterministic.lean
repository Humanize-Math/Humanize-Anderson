import FixedMass.PhysicalMarkedFlowCellLocality
import FixedMass.PhysicalCoarsePolynomialWeight

/-! The exponential decay of the mixed marked kernel gives a
radius-independent deterministic bound in each fixed weighted test. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance physicalMarkedFlowDeterministicFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_abs_physicalMarkedFlowCellPairing_univ_le
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r ρ : ℝ}
      [Fact (0 < (1:ℝ)/ρ)] [Fact (0 < (1:ℝ)/r)]
      (hr : 0 < r) (hρ : 0 < ρ), ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω), physicalScreeningGapAt m hm hρ δ (U.operator ω) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {H : ℝ}, 0 ≤ H →
      (∀ x y, ‖ψ (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      |physicalMarkedFlowCellPairing hm hρ hα U ψ univ ω| ≤ B*H := by
  obtain ⟨A,γ,hA,hγ,hKernel⟩ := exists_physicalMarkedFlowKernel_decay_and_locality hm hδ hα hα'
  obtain ⟨M,hM,hMass⟩ := exists_unitTorus_integral_exp_distance_le_all_scales hγ
  obtain ⟨D,hD,hIntegral⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨A*M*D,by positivity,?_⟩
  intro Ω _ r ρ _ _ hr hρ hHalf hπ hTime U ω hGap ψ H hH hψ
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let F (z : UnitTorus × UnitTorus) := physicalMarkedFlowKernel ht m ρ α
    (effectivePotential K (U.operator ω)) (effectiveMarked K (U.operator ω)) z.1 z.2
  let W : UnitTorus → ℝ := coarsePolynomialWeight r
  let ν : Measure UnitTorus := volume
  let G (z : UnitTorus × UnitTorus) := H/r^4*(A/ρ^4)*(W z.1*Real.exp (-γ*(dist z.1 z.2/ρ)))
  have hDecay (x y : UnitTorus) : ρ^4*|F (x,y)| ≤ A*Real.exp (-γ*(dist x y/ρ)) := by
    have h := hKernel hρ hHalf hπ hTime (R := 32*Real.pi*ρ)
      ((le_of_eq (by field_simp [Real.pi_ne_zero]))) 0 U U ω ω hGap hGap (ae_of_all _ fun _ _ => rfl) x y
    exact h.1
  have hFC : Continuous F := continuous_physicalMarkedFlowKernel_of_gap hm hδ hρ hα hα' U ω hGap
  have hWC : Continuous W := continuous_coarsePolynomialWeight r
  have hC : Continuous G := by dsimp only [G]; fun_prop
  have hI : Integrable G (ν.prod ν) := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFI : Integrable (fun z => ψ z*F z) (ν.prod ν) :=
    (ψ.continuous.mul hFC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPoint (z : UnitTorus × UnitTorus) : |ψ z*F z| ≤ G z := by
    have h₀ : |ψ z| ≤ H/r^4*W z.1 := by simpa only [Real.norm_eq_abs] using hψ z.1 z.2
    have h₁ : |F z| ≤ (A/ρ^4)*Real.exp (-γ*(dist z.1 z.2/ρ)) := by
      have h := (le_div_iff₀ (pow_pos hρ 4)).2 (by simpa only [mul_comm (ρ^4)] using hDecay z.1 z.2)
      exact h.trans_eq (by ring)
    rw [abs_mul]
    exact (mul_le_mul h₀ h₁ (abs_nonneg _) (mul_nonneg (by positivity) (coarsePolynomialWeight_nonneg _))).trans_eq
      (by dsimp only [G]; ring)
  have hI' : (∫ z, G z ∂ν.prod ν) ≤ A*M*D*H := by
    rw [integral_prod G hI]
    have hAux (x : UnitTorus) : (∫ y, G (x,y) ∂ν) ≤ (H/r^4*(A*M))*W x := by
      dsimp only [G]
      simp_rw [← mul_assoc,integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hMass hρ x) (show 0 ≤ H/r^4*(A/ρ^4)*W x by
        have := coarsePolynomialWeight_nonneg (r := r) x
        positivity)).trans_eq ?_
      field_simp [hρ.ne']
      <;> ring
    have hWI : Integrable W ν := hWC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_mono hI.integral_prod_left (hWI.const_mul _) hAux).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hIntegral hr) (by positivity)).trans_eq (by field_simp [hr.ne'] <;> ring)
  change |∫ z in (univ : Set UnitTorus) ×ˢ univ, ψ z*F z ∂ν.prod ν| ≤ _
  rw [univ_prod_univ,Measure.restrict_univ]
  exact abs_integral_le_integral_abs.trans ((integral_mono
    (by simpa only [Real.norm_eq_abs] using hFI.norm) hI hPoint).trans hI')

end FixedMass

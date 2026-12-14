import FixedMass.PhysicalNonlinearFrozenPath
import FixedMass.PhysicalNonlinearCellPartition

/-! The tested full time-interval flow is the actual sum of the
integrated source-cell pairings, including after centering. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem ae_sum_centered_physicalFrozenNonlinearPairing_eq_full
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [SFinite μ]
    {m r₀ α a b : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : 2*α < 1) (hab : a ≤ b)
    (U : Ω → UnitTorusOperator) (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ)) (S : I → Set UnitTorus)
    (hS : ∀ i, MeasurableSet (S i)) (hSD : Pairwise (Disjoint on S)) (hCover : ∀ x, ∃ i, x ∈ S i)
    (hInt : ∀ i, Integrable (fun p : Ω × ℝ ↦ physicalFrozenNonlinearPairing hm hr₀ hα U
      (fun z ↦ ψ z.1 z.2) (S i) p.2 p.1) (μ.prod ((volume : Measure ℝ).restrict (Ioc a b)))) :
    let F (i : I) (p : Ω) := ∫ s in a..b,
      physicalFrozenNonlinearPairing hm hr₀ hα U (fun z ↦ ψ z.1 z.2) (S i) s p
    let G (p : Ω) := ∫ s in a..b,
      physicalFrozenNonlinearPairing hm hr₀ hα U (fun z ↦ ψ z.1 z.2) univ s p
    ∀ᵐ p ∂μ, (∑ i, centeredKernelStatistic μ (F i) p) = centeredKernelStatistic μ G p := by
  intro F G
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let A (i : I) (p : Ω × ℝ) :=
    physicalFrozenNonlinearPairing hm hr₀ hα U (fun z ↦ ψ z.1 z.2) (S i) p.2 p.1
  let B (p : Ω × ℝ) := physicalFrozenNonlinearPairing hm hr₀ hα U (fun z ↦ ψ z.1 z.2) univ p.2 p.1
  have hA (i : I) : Integrable (A i) (μ.prod ν) := hInt i
  have hSum (p : Ω × ℝ) : ∑ i, A i p = B p := by
    let ρ := r₀*Real.exp p.2
    have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    let V := ordinaryEffectivePath hm r₀ U p.2
    exact sum_physicalNonlinearFlowCellPairing_eq_full ht hρ hα' V (ψ p.2) S hS hSD hCover p.1
  have hF (i : I) : F i = fun p ↦ ∫ s, A i (p,s) ∂ν := by
    funext p
    dsimp only [F,A,ν]
    rw [intervalIntegral.integral_of_le hab]
  have hG : G = fun p ↦ ∫ s, B (p,s) ∂ν := by
    funext p
    dsimp only [G,B,ν]
    rw [intervalIntegral.integral_of_le hab]
  have hTotal : (fun p ↦ ∑ i, F i p) =ᵐ[μ] G := by
    filter_upwards [ae_all_iff.2 (fun i ↦ (hA i).prod_right_ae)] with p hp
    simp_rw [hF,hG,← integral_finset_sum _ (fun i _ ↦ hp i),hSum]
  have hIntF (i : I) : Integrable (F i) μ := by
    rw [hF]
    exact (hA i).integral_prod_left
  filter_upwards [hTotal] with p hp
  simp only [centeredKernelStatistic]
  rw [Finset.sum_sub_distrib,← integral_finset_sum _ (fun i _ ↦ hIntF i),hp,integral_congr_ae hTotal]

end FixedMass

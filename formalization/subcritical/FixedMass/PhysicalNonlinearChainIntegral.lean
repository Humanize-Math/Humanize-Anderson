import FixedMass.PhysicalExponentialTailIntegral

/-! Integrating the three-edge exponential majorant in the physical
source-cell difference estimate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem exists_unitHaar_integral_exp_dist_le {β : ℝ} (hβ : 0 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ x : UnitTorus,
      (∫ y, Real.exp (-β*(dist x y/r))) ≤ B*r^4 := by
  obtain ⟨B,hB,hI⟩ := exists_unitHaar_lintegral_exp_distance_le hβ
  refine ⟨B,hB,?_⟩
  intro r hr hr₁ x
  have hC : Continuous (fun y : UnitTorus ↦ Real.exp (-β*(dist x y/r))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_const.dist continuous_id).div_const r))
  have hF : Integrable (fun y : UnitTorus ↦ Real.exp (-β*(dist x y/r))) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE := ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hL := hI hr x
  rw [← hE] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hL

private theorem integral_three_edge_chain_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (e : X → X → ℝ) (hE : Continuous (uncurry e))
    (hE₀ : ∀ a b, 0 ≤ e a b) {w : ℝ} (hw : 0 ≤ w)
    (hI : ∀ x, (∫ y, e x y ∂μ) ≤ w) (x : X) :
    (∫ y, ∫ p, e x p.1*e p.1 p.2*e p.2 y ∂μ.prod μ ∂μ) ≤ w^3 := by
  let F (z : X × (X × X)) := e x z.2.1*e z.2.1 z.2.2*e z.2.2 z.1
  let ν := μ.prod μ
  have hX : Continuous (fun p : X × X ↦ (x,p.1)) := continuous_const.prodMk continuous_fst
  have hXL : Continuous (fun z : X × (X × X) ↦ (x,z.2.1)) :=
    hX.comp continuous_snd
  have hYL : Continuous (fun z : X × (X × X) ↦ (z.2.2,z.1)) :=
    (continuous_snd.comp continuous_snd).prodMk continuous_fst
  have hFC : Continuous F :=
    ((hE.comp hXL).mul (hE.comp continuous_snd)).mul (hE.comp hYL)
  have hFI : Integrable F (μ.prod ν) :=
    hFC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK (p : X × X) : (∫ y, F (y,p) ∂μ) ≤ e x p.1*e p.1 p.2*w := by
    simp only [F,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hI p.2) (mul_nonneg (hE₀ _ _) (hE₀ _ _))
  have hG : Integrable (fun p : X × X ↦ e x p.1*e p.1 p.2*w) ν :=
    (((hE.comp hX).mul hE).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ y, ∫ p, F (y,p) ∂ν ∂μ) ≤ w^3
  rw [integral_integral_swap hFI]
  refine (integral_mono hFI.integral_prod_right hG hK).trans ?_
  rw [integral_prod _ hG]
  have hL (u : X) : (∫ v, e x u*e u v*w ∂μ) ≤ e x u*w^2 := by
    simp only [integral_mul_const,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hI u) (hE₀ _ _)) hw).trans_eq (by ring)
  have hTX : Continuous (fun u : X ↦ (x,u)) := continuous_const.prodMk continuous_id
  have hH : Integrable (fun u : X ↦ e x u*w^2) μ :=
    ((hE.comp hTX).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hG.integral_prod_left hH hL).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (hI x) (sq_nonneg _)).trans_eq (by ring)

theorem exists_integral_physicalNonlinearChain_le {β : ℝ} (hβ : 0 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ x : UnitTorus,
      (∫ y : UnitTorus, ∫ p,
        Real.exp (-β*(dist x p.1/r))*Real.exp (-β*(dist p.1 p.2/r))*Real.exp (-β*(dist p.2 y/r))
          ∂(volume : Measure UnitTorus).prod volume) ≤ B*r^12 := by
  obtain ⟨B,hB,hI⟩ := exists_unitHaar_integral_exp_dist_le hβ
  refine ⟨B^3,by positivity,?_⟩
  intro r hr hr₁ x
  let e (x y : UnitTorus) := Real.exp (-β*(dist x y/r))
  have hE : Continuous (uncurry e) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _))
  exact (integral_three_edge_chain_le volume e hE (fun _ _ ↦ Real.exp_nonneg _)
    (by positivity) (hI hr hr₁) x).trans_eq (by ring)

end FixedMass

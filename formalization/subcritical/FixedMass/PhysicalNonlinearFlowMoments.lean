import FixedMass.PhysicalNonlinearFlowEnvelope
import FixedMass.NonlinearProductMoments

/-! All-order moments of the actual ordinary nonlinear flow insertion.
The only stochastic input is the continuation rough-tail bound of
the same path. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_integral_physicalNonlinearFlowEnvelope_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {L r z₀ : ℝ} [Fact (0 < (1 : ℝ)/r)],
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hr : 0 < r), r ≤ 1/2 → 2*Real.pi*r ≤ 1 →
      4*(α*r^2) ≤ 1 → ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun ω ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → P (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x y : UnitTorus) (n : ℕ),
        Integrable (fun ω ↦ |physicalNonlinearFlowEnvelope ht m r α (V ω) x y|^n) P ∧
        (∫ ω, |physicalNonlinearFlowEnvelope ht m r α (V ω) x y|^n ∂P) ≤
          (B*(2*z₀^2+4*C^2*(n : ℝ)/L))^n := by
  obtain ⟨B,hB,hFlow⟩ := exists_abs_physicalNonlinearFlowEnvelope_le_rough hm hα.le hα'
  obtain ⟨C,hC,hMom⟩ := exists_screenedRoughKernelSupremum_all_moments hm hδ hα hc hA hz₁
  obtain ⟨D,hD,hCap⟩ := exists_physicalRoughKernelEnvelope_le_of_gap hm hδ hα
  refine ⟨B,C,hB,hC,?_⟩
  intro Ω _ P _ L r z₀ _ hL hz₀ hzUpper hr hHalf hπ hTime U hGap ht V hTail x y n
  have hr₁ : r ≤ 1 := hHalf.trans (by norm_num)
  let R (u : UnitTorus) (ω : Ω) := physicalRoughKernelSupremum ht r (V ω) u
  let F (ω : Ω) := physicalNonlinearFlowEnvelope ht m r α (V ω) x y
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst
  have hRm (u : UnitTorus) : Measurable (R u) := measurable_physicalRoughKernelSupremum ht hr V hV u
  have hFm : Measurable F := measurable_physicalNonlinearFlowEnvelope ht m r α V hV x y
  have hR₀ (u : UnitTorus) (ω : Ω) : 0 ≤ R u ω := physicalRoughKernelSupremum_nonneg ht hr (V ω) u
  have hRb : ∀ᵐ ω ∂P, ∀ u, R u ω ≤ D := hGap.mono fun ω hω u ↦
    (physicalRoughKernelSupremum_le_iff ht hr (V ω) u).2 fun a _ b ↦ hCap hr hr₁ hπ hTime U ω hω a b
  have hEnvelope : ∀ᵐ ω ∂P, |F ω| ≤ B*(R x ω*R y ω) := by
    filter_upwards [hGap] with ω hω
    have hInv := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) (div_pos hδ (sq_pos_of_pos hr))
      (U.operator ω) (U.operator_inner_symmetric ω) hω
    have hSym : ∀ f g, ⟪V ω f,g⟫_ℂ = ⟪f,V ω g⟫_ℂ :=
      effectivePotential_inner_symmetric hm (pow_pos hr 2) hInv (U.operator_inner_symmetric ω)
    exact hFlow ht hr hHalf (V ω) hSym x y
  have hP (u : UnitTorus) (k : ℕ) : Integrable (fun ω ↦ (R u ω)^k) P := by
    refine (integrable_const (D^k)).mono' ((hRm u).pow_const _).aestronglyMeasurable ?_
    filter_upwards [hRb] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg (hR₀ _ _) _)]
    exact pow_le_pow_left₀ (hR₀ _ _) (hω u) _
  by_cases hn : n = 0
  · simp [hn]
  have hn₂ : 0 < 2*n := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn)
  let a := z₀+C*Real.sqrt (2*n : ℕ)/Real.sqrt L
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hVar (u : UnitTorus) : (∫ ω, (R u ω)^(2*n) ∂P) ≤ a^(2*n) :=
    (eLpNorm_nonneg_nat_le_iff P (hR₀ u) ha hn₂ (hP u (2*n))).1
      (hMom P hL hz₀ hzUpper hr hr₁ hπ hTime U hGap hTail u (2*n) hn₂)
  obtain ⟨hF,hFM⟩ := integral_abs_pow_le_of_local_envelope_product P hFm hB hEnvelope n
    (hP x _) (hP y _) (hVar x) (hVar y)
  refine ⟨hF,hFM.trans (pow_le_pow_left₀ (mul_nonneg hB (sq_nonneg _)) ?_ _)⟩
  apply mul_le_mul_of_nonneg_left _ hB
  dsimp only [a]
  have hSq : (C*Real.sqrt (2*n : ℕ)/Real.sqrt L)^2 = 2*C^2*(n : ℝ)/L := by
    rw [div_pow,mul_pow,Real.sq_sqrt hL.le,Real.sq_sqrt (by positivity)]
    push_cast
    ring
  let b := C*Real.sqrt (2*n : ℕ)/Real.sqrt L
  have hB₂ : b^2 = 2*C^2*(n : ℝ)/L := hSq
  change (z₀+b)^2 ≤ _
  calc
    _ ≤ 2*z₀^2+2*b^2 := by nlinarith only [sq_nonneg (z₀-b)]
    _ = _ := by rw [hB₂]; ring

end FixedMass

import FixedMass.PhysicalMarkedResponseErrorRate
import FixedMass.PhysicalOrdinaryJumpBudget
import FixedMass.PhysicalMarkedClockInitial

/-! Scalar cutoff estimates and the actual microscopic marked
zero-mode bound at the start of the selected clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedTerminalScalarsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem covarianceClockErrorRate_mono_exponent {strength L R : ℝ} (hStrength : 0 ≤ strength)
    (hL : 1 ≤ L) {p q : ℕ} (h : p ≤ q) :
    covarianceClockErrorRate strength p L R ≤ covarianceClockErrorRate strength q L R := by
  have hl : 1 ≤ 1+Real.log L := by linarith only [Real.log_nonneg hL]
  have hLp : 0 ≤ L := zero_le_one.trans hL
  unfold covarianceClockErrorRate
  exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl h) (by positivity)) _) _

theorem eventually_physicalMarked_jump_budget {strength A : ℝ} (hStrength : 0 < strength) (hA : 0 ≤ A) :
    ∀ᶠ ε in cutoffFilter,
      ∀ n : ℕ, (n:ℝ) ≤ A*logCutoff ε →
      let L := logCutoff ε
      let g := coupling strength ε
      (n:ℝ)*L⁻¹^6 ≤ g^2 ∧ (n:ℝ)*L⁻¹^6 ≤ L^(-3:ℝ) := by
  have hSmall := (coupling_tendsto_real_cutoff_zero strength).eventually_le_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_physicalOrdinary_jump_budget hStrength hA (D := 1) zero_le_one,
    tendsto_logCutoff_atTop.eventually_ge_atTop (max 1 A),hSmall] with ε hJump hL hg₁ n hn L g
  have hL₁ := (le_max_left 1 A).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hg : 0 ≤ g := div_nonneg hStrength.le (Real.sqrt_nonneg _)
  have hJ := (hJump n hn).1
  simp only [mul_one] at hJ
  refine ⟨hJ.trans (pow_le_pow_of_le_one hg hg₁ (by decide : 2 ≤ 5)),?_⟩
  have hL' := (le_max_right 1 A).trans hL
  have hRpow : L^(-3:ℝ) = L⁻¹^3 := by
    rw [show (-3:ℝ) = -(3:ℕ) by norm_num,Real.rpow_neg hL₀.le,Real.rpow_natCast,inv_pow]
  have h : (n:ℝ)*L⁻¹^6 ≤ (A*L)*L⁻¹^6 := mul_le_mul_of_nonneg_right hn (by positivity)
  have h' : (A*L)*L⁻¹^6 ≤ (L*L)*L⁻¹^6 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL' hL₀.le) (by positivity)
  rw [hRpow]
  exact (h.trans h').trans ((show (L*L)*L⁻¹^6 = L⁻¹^4 by field_simp [hL₀.ne']; ring).le.trans
    (pow_le_pow_of_le_one (inv_nonneg.mpr hL₀.le) (inv_le_one_of_one_le₀ hL₁) (by decide : 3 ≤ 4)))

theorem physicalMarkedTerminal_coeff_margin {strength L T : ℝ} (hStrength : 0 < strength)
    (hL : 0 < L) (hT : T ≤ L) :
    discriminant strength ≤ 1-rgCoefficient*(strength*L^(-1/2:ℝ))^2*T := by
  let g := strength*L^(-1/2:ℝ)
  have hEq : L*g^2 = strength^2 := by
    dsimp only [g]
    rw [mul_pow,← Real.rpow_mul_natCast hL.le,show (-1/2:ℝ)*(2:ℕ) = -1 by norm_num,Real.rpow_neg_one]
    field_simp
  have hrg : 0 ≤ rgCoefficient := by
    rw [rgCoefficient_eq_heatContraction]
    exact mul_nonneg (by norm_num) heatContractionConstant_pos.le
  have h := mul_le_mul_of_nonneg_left hT (mul_nonneg hrg (sq_nonneg g))
  have hEq' : rgCoefficient*g^2*L = rgCoefficient*strength^2 := (by rw [← hEq]; ring)
  rw [hEq'] at h
  have hDisc : discriminant strength = 1-rgCoefficient*strength^2 := by
    rw [discriminant,rgCoefficient_eq,div_eq_mul_inv,mul_comm (strength^2)]
  rw [hDisc]
  exact sub_le_sub_left h 1

theorem markedTerminal_initial_budgets {m c Aclip B ε strength C L : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hm : 0 < m) (hc : 0 < c) (hB : 0 ≤ B) (hε : 0 < ε) (hStrength : 0 < strength)
    (hSize : B*c^2 ≤ 1/8) (hTerm : |C| * (c*ε)^2 ≤ 1/8)
    (hClip : 0 ≤ Aclip) (hg₁ : coupling strength ε ≤ 1)
    (hClipped : |C| * (c*ε)^2 ≤ Aclip*(coupling strength ε)^2)
    (q : Fin 0 → ScreeningRadius) (D : ℝ) (hTest : ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D/ε^2) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let r₀ := c*ε
    let g := coupling strength ε
    g+r₀^2*|C| ≤ (1+Aclip)*g ∧
    (g+r₀^2*|C|)^2+r₀^2*|C| ≤ ((1+Aclip)^2+Aclip)*g^2 ∧
    ‖physicalMarkedClockMass μ (r₀ := r₀) hm (physicalScreeningValidOnProduct hm U₀ q).operator 0-1‖ ≤
      (2*Aclip+5*(c^4*D^2+Aclip^2))*g^2 := by
  intro μ U₀ r₀ g
  have hg : 0 ≤ g := div_nonneg hStrength.le (Real.sqrt_nonneg _)
  have hT : r₀^2*|C| ≤ Aclip*g^2 := by simpa only [r₀,g,mul_comm] using hClipped
  have hgg : g^2 ≤ g := by nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg₁)]
  have hβ : g+r₀^2*|C| ≤ (1+Aclip)*g :=
    (add_le_add_left (hT.trans (mul_le_mul_of_nonneg_left hgg hClip)) _).trans_eq (by ring)
  have hN := norm_physicalMarkedClockMass_empty_sub_one_le (L := L) (strength := strength) φ W hm hB hε hc hSize hTerm D hTest q
  have hC : |r₀^2*C| = r₀^2*|C| := by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hC₂ : (r₀^2*C)^2 ≤ Aclip^2*g^2 := by
    calc
      _ = |r₀^2*C|^2 := (sq_abs _).symm
      _ ≤ (Aclip*g^2)^2 := pow_le_pow_left₀ (abs_nonneg _) (by rwa [hC]) 2
      _ ≤ _ := (pow_le_pow_left₀ (mul_nonneg hClip (sq_nonneg _)) (mul_le_mul_of_nonneg_left hgg hClip) 2).trans_eq (by ring)
  change ‖physicalMarkedClockMass μ (r₀ := r₀) hm (physicalScreeningValidOnProduct hm U₀ q).operator 0-1‖ ≤
    2*|r₀^2*C|+5*(c^4*D^2*g^2+(r₀^2*C)^2) at hN
  rw [hC] at hN
  exact ⟨hβ,(add_le_add (pow_le_pow_left₀ (by positivity) hβ 2) hT).trans_eq (by ring),
    hN.trans ((add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num)) (mul_le_mul_of_nonneg_left
      (add_le_add_left hC₂ _) (by norm_num))).trans_eq (by ring))⟩

end FixedMass

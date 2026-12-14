import FixedMass.RoughIntegralMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A direct exponential tail from the all-order linear moment bound
when the tested term has no small source-cell factor. -/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

theorem measure_abs_gt_le_of_linear_pow_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) {L z J S₀ S D : ℝ} (hL : 0 < L) (hz : 0 < z) (hJ : 0 < J)
    (hScale : 1 ≤ L*z^2) (hS : 0 ≤ S) (hD : 0 ≤ D) (hS₀ : 0 ≤ S₀) (hSZ : S₀ ≤ S*z^2)
    (hMom : ∀ p : ℕ, 0 < p → Integrable (fun ω ↦ |X ω|^p) μ ∧
      (∫ ω, |X ω|^p ∂μ) ≤ (S₀+D*(p:ℝ)/L)^p) :
    μ.real {ω | Real.exp 1*(1+S+D*(J+1))*z^2 < |X ω|} ≤ Real.exp (-(J*L*z^2)) := by
  let p := ⌈J*L*z^2⌉₊
  let B := 1+S+D*(J+1)
  let a := Real.exp 1*B*z^2
  have hp₁ : J*L*z^2 ≤ (p:ℝ) := Nat.le_ceil _
  have hp₀ : 0 < (p:ℝ) := (show 0 < J*L*z^2 by positivity).trans_le hp₁
  have hp : 0 < p := by exact_mod_cast hp₀
  have hp₂ : (p:ℝ) ≤ (J+1)*L*z^2 := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ J*L*z^2 by positivity)).le.trans ?_
    linarith only [hScale,show (J+1)*L*z^2 = J*L*z^2+L*z^2 by ring]
  have hB : 0 < B := by dsimp only [B]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  let Y (ω : Ω) := (|X ω|/a)^p
  obtain ⟨hI,hLe⟩ := hMom p hp
  have hY : Integrable Y μ := by
    simp only [Y,div_pow]
    exact hI.div_const _
  have hμ : μ {ω | a < |X ω|} ≤ ENNReal.ofReal (∫ ω, Y ω ∂μ) :=
    hY.measure_le_integral (ae_of_all _ fun _ ↦ by dsimp only [Y]; positivity)
      (fun ω hω ↦ one_le_pow₀ ((le_div_iff₀ ha).2 (by simpa only [one_mul] using le_of_lt hω)))
  have hInt : (∫ ω, Y ω ∂μ) ≤ Real.exp (-(J*L*z^2)) := by
    have hP : (p:ℝ)/L ≤ (J+1)*z^2 :=
      (div_le_iff₀ hL).2 (hp₂.trans_eq (by ring))
    have hMomLe : S₀+D*(p:ℝ)/L ≤ B*z^2 := by
      have h := add_le_add hSZ (mul_le_mul_of_nonneg_left hP hD)
      dsimp only [B]
      refine (le_of_eq (by ring)).trans (h.trans ?_)
      linarith only [sq_nonneg z,show (1+S+D*(J+1))*z^2 = z^2+(S*z^2+D*((J+1)*z^2)) by ring]
    have hA : B*z^2/a = Real.exp (-1) := by
      dsimp only [a]
      rw [Real.exp_neg]
      field_simp [hB.ne',hz.ne',(Real.exp_pos 1).ne'] <;> ring
    simp only [Y,div_pow,integral_div]
    refine (div_le_div_of_nonneg_right hLe (pow_nonneg ha.le _)).trans ?_
    rw [← div_pow]
    have hBase : 0 ≤ (S₀+D*(p:ℝ)/L)/a := by positivity
    refine (pow_le_pow_left₀ hBase (div_le_div_of_nonneg_right hMomLe ha.le) p).trans ?_
    rw [hA,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [hp₁])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans
    ((ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ by dsimp only [Y]; positivity))).trans_le hInt)

theorem measure_centered_abs_gt_le_of_linear_pow_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) {L z J S₀ S D : ℝ} (hL : 0 < L) (hz : 0 < z) (hJ : 0 < J)
    (hScale : 1 ≤ L*z^2) (hS : 0 ≤ S) (hD : 0 ≤ D) (hS₀ : 0 ≤ S₀) (hSZ : S₀ ≤ S*z^2)
    (hMom : ∀ p : ℕ, 0 < p → Integrable (fun ω ↦ |X ω|^p) μ ∧
      (∫ ω, |X ω|^p ∂μ) ≤ (S₀+D*(p:ℝ)/L)^p) :
    μ.real {ω | (Real.exp 1*(1+S+D*(J+1))+S+D)*z^2 < |X ω-(∫ p, X p ∂μ)|} ≤
      Real.exp (-(J*L*z^2)) := by
  let A := Real.exp 1*(1+S+D*(J+1))
  have hTail := measure_abs_gt_le_of_linear_pow_moments X hL hz hJ hScale hS hD hS₀ hSZ hMom
  have hOne : 1/L ≤ z^2 :=
    (div_le_iff₀ hL).2 (by simpa only [mul_comm] using hScale)
  have hE : |∫ p, X p ∂μ| ≤ (S+D)*z^2 := by
    calc
      _ ≤ ∫ p, |X p| ∂μ := abs_integral_le_integral_abs
      _ ≤ S₀+D/L := by simpa only [pow_one,Nat.cast_one,mul_one] using (hMom 1 Nat.one_pos).2
      _ ≤ _ := by
        have h := add_le_add hSZ (mul_le_mul_of_nonneg_left hOne hD)
        rw [← mul_div_assoc,mul_one] at h
        exact h.trans_eq (by ring)
  have hSub : {ω | (A+S+D)*z^2 < |X ω-(∫ p, X p ∂μ)|} ⊆ {ω | A*z^2 < |X ω|} := by
    intro ω hω
    change A*z^2 < |X ω|
    apply lt_of_not_ge
    intro hu
    have hT := abs_add_le (X ω) (-(∫ p, X p ∂μ))
    rw [← sub_eq_add_neg,abs_neg] at hT
    have h := hT.trans (add_le_add hu hE)
    exact (not_lt_of_ge (h.trans_eq (by ring))) hω
  exact (measureReal_mono hSub).trans hTail

end FixedMass

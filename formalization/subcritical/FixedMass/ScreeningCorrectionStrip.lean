import FixedMass.CorrectionAnalytic
import FixedMass.ScreeningCorrectionKernel

/-! Uniform Gaussian decay of the correction symbol in its fixed complex strip. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem exists_norm_complexCorrectionProfile_le_gaussian {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a : ℝ}, 0 ≤ a → a ≤ A → ∀ p y : Coordinates 4,
      (∀ j, |y j| ≤ 1 / 4) →
      ‖complexCorrectionProfile (shiftedCorrectionArgument a p y)‖ ≤
        B * Real.exp (-(∑ j, p j ^ 2) / 2) := by
  let P : Set (Coordinates 4) := Icc (fun _ => -2) (fun _ => 2)
  let Y : Set (Coordinates 4) := Icc (fun _ => -(1 / 4)) (fun _ => 1 / 4)
  let K : Set (ℝ × Coordinates 4 × Coordinates 4) := (Icc 0 A).prod (P.prod Y)
  let F (z : ℝ × Coordinates 4 × Coordinates 4) :=
    complexCorrectionProfile (shiftedCorrectionArgument z.1 z.2.1 z.2.2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hShift : Continuous (fun z : ℝ × Coordinates 4 × Coordinates 4 =>
      shiftedCorrectionArgument z.1 z.2.1 z.2.2) := by
    unfold shiftedCorrectionArgument
    fun_prop
  have hF : ContinuousOn F K := by
    intro z hz
    have hZ : z.1 ∈ Icc 0 A ∧ z.2.1 ∈ P ∧ z.2.2 ∈ Y := hz
    have hy (j : Fin 4) : |z.2.2 j| ≤ 1 / 4 := abs_le.mpr ⟨hZ.2.2.1 j,hZ.2.2.2 j⟩
    have hPoint : ContinuousAt complexCorrectionProfile (shiftedCorrectionArgument z.1 z.2.1 z.2.2) :=
      (complexCorrectionProfile_analyticAt_shifted hZ.1.1 z.2.1 z.2.2 hy).continuousAt
    have hComp : ContinuousAt F z := ContinuousAt.comp
      (f := fun z : ℝ × Coordinates 4 × Coordinates 4 => shiftedCorrectionArgument z.1 z.2.1 z.2.2)
      (x := z) hPoint hShift.continuousAt
    exact hComp.continuousWithinAt
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hF
  let B₀ := max D 0 * Real.exp (5 / 8)
  let B₁ := 2 * (A + 1 / 4 + 2) * Real.exp (1 / 4)
  let B := max B₀ B₁
  have hB₀ : 0 ≤ B₀ := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  refine ⟨B,hB₀.trans (le_max_left _ _),?_⟩
  intro a ha haA p y hy
  let S := ∑ j : Fin 4, p j ^ 2
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS : 5 / 4 ≤ S
  · have hDecay := norm_complexCorrectionProfile_largeMomentum ha haA p y hy hS
    have hExp : 1 ≤ Real.exp (S / 2) := by rw [Real.one_le_exp_iff]; positivity
    have hGrowth : A + S + 1 / 4 ≤ (A + 1 / 4 + 2) * Real.exp (S / 2) := by
      have h := Real.add_one_le_exp (S / 2)
      have hMul := mul_le_mul_of_nonneg_left hExp (show 0 ≤ A + 1 / 4 from by positivity)
      nlinarith only [h,hMul]
    change ‖complexCorrectionProfile (shiftedCorrectionArgument a p y)‖ ≤ B * Real.exp (-S / 2)
    calc
      _ ≤ 2 * (A + S + 1 / 4) * Real.exp (1 / 4) * Real.exp (-S) := hDecay
      _ ≤ 2 * ((A + 1 / 4 + 2) * Real.exp (S / 2)) * Real.exp (1 / 4) * Real.exp (-S) := by
        gcongr
      _ = B₁ * (Real.exp (S / 2) * Real.exp (-S)) := by dsimp only [B₁]; ring
      _ = B₁ * Real.exp (-S / 2) := by rw [← Real.exp_add, show S / 2 + -S = -S / 2 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hp (j : Fin 4) : |p j| ≤ 2 := by
      have h := (Finset.single_le_sum (f := fun i : Fin 4 => p i ^ 2)
        (fun i (_ : i ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ j)).trans (le_of_not_ge hS)
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).1
      rw [sq_abs]
      exact h.trans (by norm_num)
    have hMem : (a,p,y) ∈ K :=
      ⟨⟨ha,haA⟩,⟨fun j => (abs_le.mp (hp j)).1, fun j => (abs_le.mp (hp j)).2⟩,
        ⟨fun j => (abs_le.mp (hy j)).1, fun j => (abs_le.mp (hy j)).2⟩⟩
    have hDecay := hD (a,p,y) hMem
    change ‖complexCorrectionProfile (shiftedCorrectionArgument a p y)‖ ≤ D at hDecay
    change ‖complexCorrectionProfile (shiftedCorrectionArgument a p y)‖ ≤ B * Real.exp (-S / 2)
    have hExp : 1 ≤ Real.exp (5 / 8) * Real.exp (-S / 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith only [le_of_not_ge hS]
    calc
      _ ≤ max D 0 := hDecay.trans (le_max_left _ _)
      _ ≤ max D 0 * (Real.exp (5 / 8) * Real.exp (-S / 2)) := le_mul_of_one_le_right (le_max_right _ _) hExp
      _ = B₀ * Real.exp (-S / 2) := by simp only [B₀, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem scaled_complexCorrectionProfile_eq {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (k : Grid 4) :
    ((r ^ 2 : ℝ)⁻¹ : ℂ) * complexCorrectionProfile
      (shiftedCorrectionArgument (r ^ 2 * m) (r • periodicFrequency 1 k) 0) =
        (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ) := by
  let t := r ^ 2 * massiveFrequency m k
  have ht : 0 < t := mul_pos (sq_pos_of_pos hr) (massiveFrequency_pos hm k)
  have hArg : shiftedCorrectionArgument (r ^ 2 * m) (r • periodicFrequency 1 k) 0 = (t : ℂ) := by
    unfold shiftedCorrectionArgument t massiveFrequency squareSum
    simp only [Pi.zero_apply, Pi.smul_apply, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul,
      mul_pow, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sum]
    push_cast
    rw [← Finset.mul_sum]
    ring
  rw [hArg, complexCorrectionProfile_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_exp,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold t correctionSymbol
  field_simp [pow_ne_zero 2 hr.ne']

end FixedMass

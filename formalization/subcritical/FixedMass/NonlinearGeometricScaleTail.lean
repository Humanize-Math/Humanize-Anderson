import FixedMass.NonlinearGeometricScaleSum
import Mathlib.MeasureTheory.Measure.Real

/-! Summing the genuine one-increment deviations over the geometric
radii costs only the finite union factor in the exceptional probability. -/

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

theorem measureReal_finset_sum_abs_gt_le {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset I) (X : I → Ω → ℝ)
    (u : I → ℝ) (v : ℝ) (hV : ∀ i ∈ s, μ.real {ω | u i < |X i ω|} ≤ v) :
    μ.real {ω | (∑ i ∈ s, u i) < |∑ i ∈ s, X i ω|} ≤ (s.card:ℝ)*v := by
  let Bad (i : s) := {ω | u i.1 < |X i.1 ω|}
  have hCover : {ω | (∑ i ∈ s, u i) < |∑ i ∈ s, X i ω|} ⊆ ⋃ i, Bad i := by
    intro ω hω
    by_contra hb
    have hPoint (i : I) (hi : i ∈ s) : |X i ω| ≤ u i :=
      le_of_not_gt (fun h ↦ hb (mem_iUnion.2 ⟨⟨i,hi⟩,h⟩))
    exact (not_lt_of_ge ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hPoint))) hω
  calc
    _ ≤ μ.real (⋃ i, Bad i) := measureReal_mono hCover
    _ ≤ ∑ i : s, μ.real (Bad i) := measureReal_iUnion_fintype_le Bad
    _ ≤ ∑ _ : s, v := Finset.sum_le_sum fun i _ ↦ hV i.1 i.2
    _ = _ := by simp

set_option maxHeartbeats 1300000 in
theorem exists_measure_geometric_nonlinear_increments_abs_gt_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (s : Finset ℕ) (X : ℕ → Ω → ℝ) {η z L U C J : ℝ},
      0 < η → η ≤ 1 → 0 < z → 1 ≤ L → 0 ≤ U → 0 ≤ C →
      let q (j : ℕ) := η*Real.exp (-δ*(j:ℝ))
      let u (j : ℕ) := 1+|Real.log (q j)|+|Real.log z|
      (∀ j ∈ s, u j ≤ U) →
      (∀ j ∈ s, μ.real {ω | C*(u j^4*((z/Real.sqrt L)*(1+Real.log L)^k+z^2*(q j)^2)+z^2*(q j)^3)
        < |X j ω|} ≤ 4*Real.exp (-(J*L*z^2))) →
      μ.real {ω | C*((s.card:ℝ)*U^4*(z/Real.sqrt L)*(1+Real.log L)^k +
        B*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4) < |∑ j ∈ s, X j ω|} ≤
        (s.card:ℝ)*(4*Real.exp (-(J*L*z^2))) := by
  obtain ⟨B,hB,hGeo⟩ := exists_nonlinear_geometric_scale_log_sum_le hδ 4
  refine ⟨2*B,by positivity,?_⟩
  intro Ω _ μ _ s X η z L U C J hη hη₁ hz hL hU hC q u hU' hTail
  let a := (z/Real.sqrt L)*(1+Real.log L)^k
  let b := z^2
  let S := (1+|Real.log η|+|Real.log z|)^4
  let T (j : ℕ) := C*(u j^4*(a+b*(q j)^2)+b*(q j)^3)
  have ha : 0 ≤ a := by
    have hLog : 0 ≤ 1+Real.log L := add_nonneg zero_le_one (Real.log_nonneg hL)
    dsimp only [a]
    positivity
  have hb : 0 ≤ b := sq_nonneg _
  have hGeo' : (∑ j ∈ s, (q j)^2*(u j)^4) ≤ B*η^2*S := hGeo hη hη₁ hz s
  have hOne (j : ℕ) : 1 ≤ u j := (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hQ (j : ℕ) : 0 ≤ q j := mul_nonneg hη.le (Real.exp_nonneg _)
  have hQ₁ (j : ℕ) : q j ≤ 1 := by
    have hExp : Real.exp (-δ*(j:ℝ)) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg _))
    exact (mul_le_of_le_one_right hη.le hExp).trans hη₁
  have hTerm (j : ℕ) (hj : j ∈ s) : T j ≤ C*(U^4*a+2*b*((q j)^2*(u j)^4)) := by
    have hU₀ : 0 ≤ u j := zero_le_one.trans (hOne j)
    have hL₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU₀ (hU' j hj) 4) ha
    have hL₂ : (q j)^3 ≤ (q j)^2*(u j)^4 := by
      exact (show (q j)^3 ≤ (q j)^2 by
        rw [show (3:ℕ) = 2+1 by norm_num,pow_add,pow_one]
        exact mul_le_of_le_one_right (sq_nonneg _) (hQ₁ j)).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (hOne j)))
    have h₃ := mul_le_mul_of_nonneg_left hL₂ hb
    dsimp only [T]
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith only [hL₁,h₃]
  have hSum : (∑ j ∈ s, T j) ≤ C*((s.card:ℝ)*U^4*a+2*B*b*η^2*S) := by
    refine (Finset.sum_le_sum hTerm).trans ?_
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hGeo' (show 0 ≤ 2*b by positivity)) _) hC |>.trans_eq ?_
    ring
  have hSum' : (∑ j ∈ s, T j) ≤ C*((s.card:ℝ)*U^4*(z/Real.sqrt L)*(1+Real.log L)^k +
      2*B*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4) := hSum.trans_eq (by dsimp only [a,b,S]; ring)
  exact (measureReal_mono (fun _ hp ↦ hSum'.trans_lt hp)).trans
    (measureReal_finset_sum_abs_gt_le s X T _ hTail)

end FixedMass

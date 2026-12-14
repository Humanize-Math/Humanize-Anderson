import FixedMass.NonlinearBernsteinTruncation

/-! The two-scale Bernstein bound on the same localized cells, before
the union over the finite colouring. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1300000 in
theorem measure_weighted_nonlinearCells_abs_ge_le
    {I : Type*} [Fintype I] (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    {S D v W τ : ℝ} (hS : 0 ≤ S) (hD : 0 < D) (hDS : D ≤ S)
    (hv : 0 ≤ v) (hW : 0 < W) (hτ : 0 < τ)
    (hPow : ∀ i (n : ℕ), Integrable (fun p ↦ |X i p|^n) μ)
    (hMom : ∀ i (n : ℕ), (∫ p, |X i p|^n ∂μ) ≤ (S+D*n)^n)
    (w : I → ℝ) (hw₁ : ∀ i, |w i| ≤ W) (hw₂ : (∑ i, w i^2) ≤ v) :
    let c := 16*Real.exp 5
    let A := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*c)*S*Real.sqrt (v*τ)+8*c*D*W*τ
    μ.real {p | A ≤ |∑ i, w i*(X i p-∫ u, X i u ∂μ)|} ≤ 4*Real.exp (-τ) := by
  intro c A
  let b := (2*c*D)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  let T (i : I) (p : Ω) := nonlinearCellTruncation S (X i p)
  let H (i : I) (p : Ω) := X i p - T i p
  let Tc (i : I) (p : Ω) := T i p - ∫ u, T i u ∂μ
  let Hc (i : I) (p : Ω) := H i p - ∫ u, H i u ∂μ
  have hTm (i : I) : Measurable (T i) := measurable_const.max (measurable_const.min (hX i))
  have hHm (i : I) : Measurable (H i) := (hX i).sub (hTm i)
  have hTI (i : I) : Integrable (T i) μ := (integrable_const (2*S)).mono' (hTm i).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      exact abs_nonlinearCellTruncation_le hS (X i p))
  have hXI (i : I) : Integrable (X i) μ :=
    (integrable_norm_iff (hX i).aestronglyMeasurable).1 (by simpa only [Real.norm_eq_abs,pow_one] using hPow i 1)
  have hTcm (i : I) : Measurable (Tc i) := (hTm i).sub_const _
  have hHcm (i : I) : Measurable (Hc i) := (hHm i).sub_const _
  have hTcInd : iIndepFun Tc μ := hInd.comp
    (fun i a ↦ nonlinearCellTruncation S a - ∫ u, T i u ∂μ)
    (fun _ ↦ (measurable_const.max (measurable_const.min measurable_id)).sub_const _)
  have hHcInd : iIndepFun Hc μ := hInd.comp
    (fun i a ↦ a - nonlinearCellTruncation S a - ∫ u, H i u ∂μ)
    (fun _ ↦ (measurable_id.sub (measurable_const.max (measurable_const.min measurable_id))).sub_const _)
  have hTc (i : I) (t : ℝ) : Integrable (fun p ↦ Real.exp (t*Tc i p)) μ ∧
      mgf (Tc i) μ t ≤ Real.exp ((2*(4*S)^2*Real.exp 1)*t^2/2) := by
    have h := centered_nonlinearCellTruncation_quadratic_mgf (μ := μ) (hX i) hS t
    refine ⟨h.1,h.2.trans_eq ?_⟩
    congr 1
    ring
  have hHc (i : I) (t : ℝ) (ht : |t| ≤ b) : Integrable (fun p ↦ Real.exp (t*Hc i p)) μ ∧
      mgf (Hc i) μ t ≤ Real.exp ((4*(c*D)^2)*t^2/2) := by
    have hC : 0 < c*D := mul_pos hc hD
    have ht' : |t| * (c*D) ≤ 1/2 := by
      dsimp only [b] at ht
      have h := mul_le_mul_of_nonneg_right ht hC.le
      exact h.trans_eq (by field_simp [hc.ne',hD.ne'] <;> ring)
    have h := centered_nonlinearCellExcess_local_mgf (hX i) hS hD (hPow i) (hMom i) ht'
    refine ⟨h.1,h.2.trans_eq ?_⟩
    congr 1
    ring
  let Tsum (p : Ω) := ∑ i, w i * Tc i p
  let Hsum (p : Ω) := ∑ i, w i * Hc i p
  let aT := Real.sqrt (2*(∑ i, w i^2*(2*(4*S)^2*Real.exp 1))*τ) + 2*τ/(b/W)
  let aH := Real.sqrt (2*(∑ i, w i^2*(4*(c*D)^2))*τ) + 2*τ/(b/W)
  have hTailT : μ.real {p | aT ≤ |Tsum p|} ≤ 2*Real.exp (-τ) :=
    weighted_independent_cells_local_tail Tc hTcm hTcInd w (fun _ ↦ 2*(4*S)^2*Real.exp 1)
      (fun _ ↦ by positivity) hb hW hτ hw₁ (fun i t _ ↦ (hTc i t).1) (fun i t _ ↦ (hTc i t).2)
  have hTailH : μ.real {p | aH ≤ |Hsum p|} ≤ 2*Real.exp (-τ) :=
    weighted_independent_cells_local_tail Hc hHcm hHcInd w (fun _ ↦ 4*(c*D)^2)
      (fun _ ↦ by positivity) hb hW hτ hw₁ (fun i t ht ↦ (hHc i t ht).1) (fun i t ht ↦ (hHc i t ht).2)
  have hSplit (p : Ω) : (∑ i, w i*(X i p-∫ u, X i u ∂μ)) = Tsum p+Hsum p := by
    dsimp only [Tsum,Hsum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Tc,Hc,H]
    rw [integral_sub (hXI i) (hTI i)]
    ring
  have hDen : 2*τ/(b/W) = 4*c*D*W*τ := by dsimp only [b]; field_simp [hc.ne',hD.ne',hW.ne']; ring
  have hTvar : Real.sqrt (2*(∑ i, w i^2*(2*(4*S)^2*Real.exp 1))*τ) ≤
      (8*Real.sqrt (Real.exp 1))*S*Real.sqrt (v*τ) := by
    rw [← Finset.sum_mul]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw₂ (by positivity)) (by norm_num)) hτ.le)).trans_eq ?_
    rw [show 2*(v*(2*(4*S)^2*Real.exp 1))*τ = (8*S)^2*Real.exp 1*(v*τ) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring
  have hHvar : Real.sqrt (2*(∑ i, w i^2*(4*(c*D)^2))*τ) ≤
      (2*Real.sqrt 2*c)*S*Real.sqrt (v*τ) := by
    rw [← Finset.sum_mul]
    have hCD : (c*D)^2 ≤ (c*S)^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hDS hc.le) 2
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hw₂ (mul_le_mul_of_nonneg_left hCD (by norm_num))
        (by positivity) hv) (by norm_num)) hτ.le)).trans_eq ?_
    rw [show 2*(v*(4*(c*S)^2))*τ = (2*c*S)^2*2*(v*τ) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring
  have hA : aT+aH ≤ A := by
    dsimp only [aT,aH,A]
    rw [hDen]
    exact (add_le_add (add_le_add_right hTvar _) (add_le_add_right hHvar _)).trans_eq (by ring)
  have hSub : {p | A ≤ |∑ i, w i*(X i p-∫ u, X i u ∂μ)|} ⊆
      {p | aT ≤ |Tsum p|} ∪ {p | aH ≤ |Hsum p|} := by
    intro p hp
    by_contra hNo
    have h1 : |Tsum p| < aT := lt_of_not_ge (fun h ↦ hNo (Or.inl h))
    have h2 : |Hsum p| < aH := lt_of_not_ge (fun h ↦ hNo (Or.inr h))
    have hlt : |∑ i, w i*(X i p-∫ u, X i u ∂μ)| < A := by
      rw [hSplit]
      exact ((abs_add_le _ _).trans_lt (add_lt_add h1 h2)).trans_le hA
    exact (not_le_of_gt hlt) hp
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hTailT hTailH).trans_eq (by ring)))

end FixedMass

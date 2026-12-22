import Critical.Membership
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Projected spectral columns in §15. The Fourier ball for a single
variable contains the output frequencies of the kernel projection.
The estimate follows by Bessel in the input variable and Parseval in
the spectral basis. It does not require the inverse itself to be
Hilbert–Schmidt.
-/

noncomputable section
namespace Critical.Column
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

private def box (s : ℝ) : Finset (Grid 4) :=
  Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-⌊Real.exp s / 4⌋ : ℤ) ⌊Real.exp s / 4⌋

/-- The frequency projection Π(exp s) with the physical lattice 2πℤ⁴. -/
def modes (s : ℝ) : Finset (Grid 4) :=
  (box s).filter fun k => frequency k ≤ Real.exp (2*s)

theorem mem_modes {s : ℝ} {k : Grid 4} :
    k ∈ modes s ↔ frequency k ≤ Real.exp (2*s) := by
  rw [modes, Finset.mem_filter, and_iff_right_iff_imp]
  intro hk
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : (gridPoint (2*Real.pi/1) k i)^2 ≤ frequency k :=
    Finset.single_le_sum (f := fun b => (gridPoint (2*Real.pi/1) k b)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hp : 4 ≤ 2*Real.pi/1 := by linarith only [Real.one_le_pi_div_two]
  have h : |(k i : ℝ)| ≤ Real.exp s / 4 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    refine le_trans ?_ (hi.trans hk)
    rw [← sq_abs (gridPoint _ _ _), gridPoint, abs_mul,
      abs_of_pos (show 0 < 2*Real.pi/1 by positivity)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) 2
  rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
  exact ⟨neg_le.mp (abs_le.mp h).1,(abs_le.mp h).2⟩

theorem card {s : ℝ} (hs : 1 ≤ s) : ((modes s).card : ℝ) ≤ Real.exp (4*s) := by
  let d := Real.exp s / 4
  have hd : (0 : ℤ) ≤ ⌊d⌋ := Int.floor_nonneg.mpr (by unfold d; positivity)
  have ht : (((Finset.Icc (-⌊d⌋ : ℤ) ⌊d⌋).card : ℕ) : ℝ) ≤ Real.exp s := by
    have h := Int.card_Icc_of_le (a := -⌊d⌋) (b := ⌊d⌋) (by omega)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    have hle : (⌊d⌋ : ℝ) ≤ Real.exp s / 4 := Int.floor_le _
    linarith only [h', hle, Real.add_one_le_exp s, hs]
  have hm : ((modes s).card : ℝ) ≤ ((box s).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le (box s) (fun k => frequency k ≤ Real.exp (2*s)))
  refine hm.trans ?_
  rw [box, Fintype.card_piFinset_const, Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) ht 4).trans_eq ?_
  rw [← Real.exp_nat_mul]
  norm_num

/-- Squared projection norm for the eigenvector vᵢ. -/
def cols (s : ℝ) (v : HilbertBasis ℕ ℂ UnitTorusL2) (i : ℕ) : ℝ :=
  ∑ k ∈ modes s, ‖⟪torusOperatorMode 1 k, v i⟫_ℂ‖^2

theorem range (s : ℝ) (v : HilbertBasis ℕ ℂ UnitTorusL2) (i : ℕ) :
    cols s v i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  refine ((torusOperatorMode_orthonormal 1).sum_inner_products_le (v i)).trans ?_
  rw [v.orthonormal.norm_eq_one, one_pow]

theorem rank {s : ℝ} (hs : 1 ≤ s) (v : HilbertBasis ℕ ℂ UnitTorusL2) (J : Finset ℕ) :
    (∑ i ∈ J, cols s v i) ≤ Real.exp (4*s) := by
  have hk (k : Grid 4) (_ : k ∈ modes s) :
      (∑ i ∈ J, ‖⟪torusOperatorMode 1 k, v i⟫_ℂ‖^2) ≤ 1 := by
    simp_rw [norm_inner_symm (torusOperatorMode 1 k)]
    refine (v.orthonormal.sum_inner_products_le _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one, one_pow]
  unfold cols
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hk).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using card hs

theorem rank_le {s : ℝ} (hs : 1 ≤ s) (v : HilbertBasis ℕ ℂ UnitTorusL2) (J : Finset ℕ)
    {C : ℝ} (hC : 1 ≤ C) :
    (∑ i ∈ J, cols s v i) ≤ C * Real.exp (4*s) :=
  (rank hs v J).trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)

/-- Parseval for each row in the eigenbasis and then summation over
the finite set of output frequencies. -/
theorem row_series (s : ℝ) (v : HilbertBasis ℕ ℂ UnitTorusL2) (R : UnitTorusOperator)
    (e : ℕ → ℝ) (h : ∀ i, R (v i) = ((e i : ℂ)⁻¹) • (v i)) :
    HasSum (fun i : ℕ => cols s v i / (e i)^2)
      (∑ k ∈ modes s, ‖R.adjoint (torusOperatorMode 1 k)‖^2) := by
  let b := torusOperatorMode 1
  let f (k : Grid 4) (i : ℕ) := ‖⟪v i, R.adjoint (b k)⟫_ℂ‖^2
  have hp (k : Grid 4) : HasSum (f k) (‖R.adjoint (b k)‖^2) := by
    have hsum : Summable (f k) := v.orthonormal.inner_products_summable _
    have hh := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (v.repr (R.adjoint (b k)))
    refine hsum.hasSum_iff.mpr ?_
    simpa [f,Real.rpow_two,HilbertBasis.repr_apply_apply] using hh.symm
  have hf : HasSum (fun i => ∑ k ∈ modes s, f k i)
      (∑ k ∈ modes s, ‖R.adjoint (b k)‖^2) :=
    hasSum_sum (fun k _ => hp k)
  apply hf.congr_fun
  intro i
  rw [cols, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f b
  rw [ContinuousLinearMap.adjoint_inner_right,h,inner_smul_left,norm_mul,Complex.norm_conj,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,
    norm_inner_symm (v i), div_eq_mul_inv, mul_comm]

private theorem row_bound (R : UnitTorusOperator) (k : Grid 4) (J : Finset (Grid 4)) :
    (∑ l ∈ J, ‖torusOperatorKernelCoeff R k l‖^2) ≤
      ‖R.adjoint (torusOperatorMode 1 k)‖^2 := by
  simp_rw [torusOperatorKernelCoeff, ← ContinuousLinearMap.adjoint_inner_left,
    norm_inner_symm (R.adjoint (torusOperatorMode 1 k))]
  exact (torusOperatorMode_orthonormal 1).sum_inner_products_le _

/-- The two-variable energy ball is contained in the strip with the
first frequency in Π(exp s). The bound holds even for s below 1. -/
theorem expansion (s : ℝ) (v : HilbertBasis ℕ ℂ UnitTorusL2) (R : UnitTorusOperator)
    (e : ℕ → ℝ) (h : ∀ i, R (v i) = ((e i : ℂ)⁻¹) • (v i)) :
    Bands.hsNorm s (kernel16 R) ^ 2 ≤ ∑' i : ℕ, cols s v i / (e i)^2 := by
  classical
  rw [Bands.hsNorm_kernel, (row_series s v R e h).tsum_eq]
  apply tsum_le_of_sum_le' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro J
  rw [← Finset.sum_filter]
  have hsub : J.filter (fun k : Mode => energy k ≤ Real.exp (2*s)) ⊆
      (modes s) ×ˢ (J.image Prod.snd) := by
    intro k hk
    obtain ⟨hj,he⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_product.mpr ⟨mem_modes.mpr ?_, Finset.mem_image_of_mem _ hj⟩
    have hn : 0 ≤ frequency k.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold energy at he
    linarith only [he, hn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [Finset.sum_product]
  exact Finset.sum_le_sum (fun k _ => row_bound R k _)

end Critical.Column

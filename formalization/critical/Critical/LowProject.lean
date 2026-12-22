import Critical.Counting

/-!
# Low-mode capture and high-energy counting in four dimensions

No eigenvalue ordering is required. The same Fourier projection at
radius exp(20N) works for all shifts of the constant Gaussian. The
kinetic estimate is used only on the samples outside the clipping set.
-/

noncomputable section
namespace Critical.LowProject
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private def box (R : ℝ) : Finset (Grid 4) :=
  Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-⌈Real.sqrt R⌉ : ℤ) ⌈Real.sqrt R⌉

private theorem box_mem {R : ℝ} (k : Grid 4) (hk : frequency k ≤ R) :
    k ∈ box R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : (gridPoint (2*Real.pi/1) k i)^2 ≤ frequency k :=
    Finset.single_le_sum (f := fun b => (gridPoint (2*Real.pi/1) k b)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hpi : 1 ≤ 2*Real.pi/1 := by linarith only [Real.one_le_pi_div_two]
  have h : |(k i : ℝ)| ≤ Real.sqrt R := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (hi.trans hk)
    rw [← sq_abs (gridPoint _ _ _), gridPoint, abs_mul,
      abs_of_pos (zero_lt_one.trans_le hpi)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hpi) 2
  have hb := abs_le.mp (h.trans (Int.le_ceil _))
  rw [Finset.mem_Icc]
  exact_mod_cast hb

/-- R is the square of the Fourier radius. -/
def modes (R : ℝ) := (box R).filter (fun k => frequency k ≤ R)

@[simp] theorem mem_modes {R : ℝ} {k : Grid 4} : k ∈ modes R ↔ frequency k ≤ R := by
  rw [modes,Finset.mem_filter]
  exact ⟨And.right,fun hk => ⟨box_mem k hk,hk⟩⟩

theorem modes_card {R : ℝ} (hR : 16 ≤ R) :
    ((modes R).card : ℝ) ≤ 81 * R^2 := by
  have h0 : 0 ≤ R := by linarith
  let d := Real.sqrt R
  have hd : 4 ≤ d := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hc : (0 : ℤ) ≤ ⌈d⌉ := Int.ceil_nonneg (by linarith)
  have ht : (((Finset.Icc (-⌈d⌉ : ℤ) ⌈d⌉).card : ℕ) : ℝ) ≤ 3*d := by
    have h := Int.card_Icc_of_le (a := -⌈d⌉) (b := ⌈d⌉) (by omega)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    linarith only [h', Int.ceil_lt_add_one d, hd]
  refine le_trans (b := ((box R).card : ℝ))
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
  rw [box,Fintype.card_piFinset_const,Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) ht 4).trans_eq ?_
  have hs : d^2 = R := Real.sq_sqrt h0
  rw [mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul d,hs]
  ring

abbrev Basis := HilbertBasis ℕ ℂ UnitTorusL2

def projection (R : ℝ) (v : Basis) (i : ℕ) :=
  ∑ k ∈ modes R, ‖⟪torusOperatorMode 1 k, v i⟫_ℂ‖^2

theorem projection_range (R : ℝ) (v : Basis) (i : ℕ) :
    projection R v i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  refine ((torusOperatorMode_orthonormal 1).sum_inner_products_le (v i)).trans ?_
  rw [v.orthonormal.norm_eq_one,one_pow]

theorem projection_sum (R : ℝ) (v : Basis) (J : Finset ℕ) :
    ∑ i ∈ J, projection R v i ≤ ((modes R).card : ℝ) := by
  unfold projection
  rw [Finset.sum_comm]
  have hb (k : Grid 4) (_ : k ∈ modes R) :
      (∑ i ∈ J, ‖⟪torusOperatorMode 1 k, v i⟫_ℂ‖^2) ≤ 1 := by
    simp_rw [norm_inner_symm (torusOperatorMode 1 k)]
    refine (v.orthonormal.sum_inner_products_le _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_pow]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using Finset.sum_le_sum hb

/-- The paper's low-spectrum projector Π_N has radius exp(20N). -/
def weight (N : ℝ) (v : Basis) (i : ℕ) := projection (Real.exp (40*N)) v i

def rank (N : ℝ) : ℝ := (modes (Real.exp (40*N))).card

theorem weight_range (N : ℝ) (v : Basis) (i : ℕ) : weight N v i ∈ Set.Icc (0:ℝ) 1 :=
  projection_range _ v i

theorem weight_sum (N : ℝ) (v : Basis) (J : Finset ℕ) : ∑ i ∈ J, weight N v i ≤ rank N :=
  projection_sum _ v J

theorem summable_weight (N : ℝ) (v : Basis) : Summable (weight N v) :=
  summable_of_sum_le (fun i => (weight_range N v i).1) (weight_sum N v)

theorem weight_measurable (N : ℝ) {Z : Type*} [MeasurableSpace Z] {v : Z → Basis} (i : ℕ)
    (hv : ∀ k, Measurable (fun z => ⟪torusOperatorMode 1 k, v z i⟫_ℂ)) :
    Measurable (fun z => weight N (v z) i) :=
  Finset.measurable_sum _ fun k _ => (hv k).norm.pow_const 2

private theorem parseval (f : UnitTorusL2) :
    (∑' k : Grid 4, ‖⟪torusOperatorMode 1 k, f⟫_ℂ‖^2) = ‖f‖^2 := by
  let e := torusOperatorFourierBasis 1
  have hp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr f)
  simpa [e,Real.rpow_two,HilbertBasis.repr_apply_apply] using hp.symm

/-- The squared exterior norm times R² is bounded by the squared
kinetic energy. This is valid for any orthonormal eigenbasis. -/
theorem exterior {R : ℝ} (hR : 0 ≤ R) (v : Basis) (i : ℕ)
    (hi : v i ∈ UnitTorusDomain) :
    R^2 * (1 - projection R v i) ≤ ‖torusFreeGenerator 1 ⟨v i,hi⟩‖^2 := by
  let f : UnitTorusDomain := ⟨v i,hi⟩
  let a := fun k => ‖⟪torusOperatorMode 1 k, v i⟫_ℂ‖^2
  let b := fun k => ‖⟪torusOperatorMode 1 k, torusFreeGenerator 1 f⟫_ℂ‖^2
  have hb (k) (hk : k ∉ modes R) : R^2 * a k ≤ b k := by
    have hfreq := lt_of_not_ge (mt mem_modes.mpr hk)
    have hm : R ≤ 1 + frequency k := by linarith
    have he := torusFreeGenerator_repr f k
    simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at he
    change ⟪torusOperatorMode 1 k, torusFreeGenerator 1 f⟫_ℂ =
      (1 + (frequency k : ℂ)) * ⟪torusOperatorMode 1 k, v i⟫_ℂ at he
    unfold b
    rw [he,← Complex.ofReal_one,← Complex.ofReal_add,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hR.trans hm),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hm 2) (sq_nonneg _)
  have hs : (∑' k, R^2 * a k) ≤ R^2 * (∑ k ∈ modes R, a k) + ‖torusFreeGenerator 1 f‖^2 := by
    apply tsum_le_of_sum_le' (add_nonneg (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    intro S
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k ∈ modes R),← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)) ?_
    refine (Finset.sum_le_sum (fun k hk => hb k (Finset.mem_filter.mp hk).2)).trans ?_
    exact (torusOperatorMode_orthonormal 1).sum_inner_products_le (torusFreeGenerator 1 f)
  rw [tsum_mul_left,show (∑' k, a k) = ‖v i‖^2 from parseval _,v.orthonormal.norm_eq_one] at hs
  change R^2 * (1 - ∑ k ∈ modes R, a k) ≤ ‖torusFreeGenerator 1 f‖^2
  linarith only [hs]


private theorem projected {R : ℝ} (hR : 0 < R) (v : Basis) (i : ℕ)
    (hi : v i ∈ UnitTorusDomain) (h : ‖torusFreeGenerator 1 ⟨v i,hi⟩‖ ≤ R/2) :
    1/2 ≤ projection R v i := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  linarith only [exterior hR.le v i hi,pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg R]

theorem rank_bound {N : ℝ} (hN : 1 ≤ N) : rank N ≤ 81*Real.exp (80*N) := by
  have he : 16 ≤ Real.exp (40*N) := by linarith only [Real.add_one_le_exp (40*N),hN]
  refine (modes_card he).trans_eq ?_
  rw [sq,← Real.exp_add,show 40*N + 40*N = 80*N by ring]

variable {N : ℝ} (v : Basis) (e : ℕ → ℝ) (hN : 1 ≤ N)
    (mem : ∀ i, v i ∈ UnitTorusDomain)
    (kinetic : ∀ i, ‖torusFreeGenerator 1 ⟨v i,mem i⟩‖ ≤ 4*(|e i| + Real.exp (6*N)))

include hN mem kinetic

/-- At the low spectral cutoff the same Π_N captures at least half
of each normalized eigenfunction, regardless of its index. -/
theorem capture (i : ℕ) (hi : |e i| ≤ Real.exp (6*N)) : 1/2 ≤ weight N v i := by
  have hs : 16 ≤ Real.exp (34*N) := by linarith only [Real.add_one_le_exp (34*N),hN]
  have hu := mul_le_mul_of_nonneg_right hs (Real.exp_pos (6*N)).le
  rw [← Real.exp_add,show 34*N + 6*N = 40*N by ring] at hu
  refine projected (Real.exp_pos _) v i (mem i) ?_
  linarith only [hu,hi,kinetic i]

/-- Weyl upper bound on the unmodified high-energy spectrum. Each
finite collection inside [-u,u] gives the same estimate, with all
multiplicities counted and without spectral ordering. -/
theorem count (u : ℝ) (hu : Real.exp (6*N) ≤ u) (J : Finset ℕ)
    (hJ : ∀ i ∈ J, |e i| ≤ u) : (J.card:ℝ) ≤ 160000*u^2 := by
  have hu' : 1 ≤ u := (Real.one_le_exp (by linarith only [hN] : 0 ≤ 6*N)).trans hu
  have hR : 16 ≤ 16*u := by linarith only [hu']
  have hc (i : ℕ) (hi : i ∈ J) : 1/2 ≤ projection (16*u) v i := by
    refine projected (by linarith only [hR]) v i (mem i) ?_
    linarith only [hJ i hi,hu,kinetic i]
  have hs := (Finset.sum_le_sum hc).trans ((projection_sum (16*u) v J).trans (modes_card hR))
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  linarith only [hs,sq_nonneg u]

end Critical.LowProject

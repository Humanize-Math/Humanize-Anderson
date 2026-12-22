import Critical.Fourier
import FixedMass.ScaleResolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The heat sandwich of §14 on the full kernel space

The coefficients of an element of H⁻¹⁶ already contain a weight of order
−8 in the Fourier energy.  The two exterior factors of the massive heat
kernel remove this weight for a cost at most 8! 2⁸ r⁻¹⁶.  The resulting
matrix defines an operator by norm convergence of finite rank sums.
-/

noncomputable section
namespace Critical.ReadoutHeat
open PAM4D FixedMass Finset Filter
open scoped FixedMass InnerProductSpace ENNReal ComplexConjugate
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev b := torusOperatorMode 1

private def piece (a : Mode → ℂ) (k : Mode) : UnitTorusOperator :=
  a k • (innerSL ℂ (b k.2)).smulRight (b k.1)

private theorem product_bessel (s : Finset Mode) (u v : UnitTorusL2) :
    ∑ k ∈ s, (‖⟪b k.1,u⟫_ℂ‖ * ‖⟪b k.2,v⟫_ℂ‖)^2 ≤ (‖u‖ * ‖v‖)^2 := by
  classical
  let t := s.image Prod.fst
  let w := s.image Prod.snd
  have h : s ⊆ t ×ˢ w := fun k hk =>
    mem_product.mpr ⟨mem_image_of_mem _ hk,mem_image_of_mem _ hk⟩
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  simp only [mul_pow, ← mul_sum, ← sum_mul]
  exact mul_le_mul ((torusOperatorMode_orthonormal 1).sum_inner_products_le u)
    ((torusOperatorMode_orthonormal 1).sum_inner_products_le v)
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem finite_bound (a : Mode → ℂ) (s : Finset Mode) :
    ‖∑ k ∈ s, piece a k‖ ≤ Real.sqrt (∑ k ∈ s, ‖a k‖^2) := by
  let T := ∑ k ∈ s, piece a k
  refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun v => ?_
  have test (u : UnitTorusL2) :
      ‖⟪u,T v⟫_ℂ‖ ≤ Real.sqrt (∑ k ∈ s, ‖a k‖^2) * (‖u‖ * ‖v‖) := by
    unfold T
    rw [ContinuousLinearMap.sum_apply,inner_sum]
    refine le_trans (b := ∑ k ∈ s, ‖a k‖ * (‖⟪b k.1,u⟫_ℂ‖ * ‖⟪b k.2,v⟫_ℂ‖))
      (norm_sum_le_of_le _ ?_) ?_
    · intro k _
      change ‖⟪u,a k • (⟪b k.2,v⟫_ℂ • b k.1)⟫_ℂ‖ ≤ _
      rw [inner_smul_right,inner_smul_right,norm_mul,norm_mul,norm_inner_symm u,
        mul_comm ‖⟪b k.2,v⟫_ℂ‖]
    · refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨by positivity,product_bessel s u v⟩) (Real.sqrt_nonneg _)
  by_cases hv : T v = 0
  · rw [hv,norm_zero]
    positivity
  have hh := test (T v)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq,mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hv)

private theorem sum_piece {a : Mode → ℂ} (ha : Summable fun k => ‖a k‖^2) :
    Summable (piece a) := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp ha (ε^2) (sq_pos_of_pos hε)
  refine ⟨s,fun t ht => (finite_bound a t).trans_lt ((Real.sqrt_lt' hε).mpr ?_)⟩
  exact (le_abs_self _).trans_lt (hs t ht)

private theorem entry_sum {a : Mode → ℂ} (ha : Summable fun k => ‖a k‖^2) (l : Mode) :
    torusOperatorKernelCoeff (∑' k, piece a k) l.1 l.2 = a l := by
  have hs := (innerSL ℂ (b l.1)).hasSum
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 (b l.2)).hasSum (sum_piece ha).hasSum)
  change HasSum (fun k => ⟪b l.1,piece a k (b l.2)⟫_ℂ)
    (torusOperatorKernelCoeff (∑' k, piece a k) l.1 l.2) at hs
  rw [← hs.tsum_eq, tsum_eq_single l]
  · change ⟪b l.1,a l • (⟪b l.2,b l.2⟫_ℂ • b l.1)⟫_ℂ = a l
    simp only [inner_smul_right,b,inner_self_eq_norm_sq_to_K,
      (torusOperatorMode_orthonormal 1).norm_eq_one, RCLike.ofReal_one,one_pow,mul_one]
  intro k hk
  change ⟪b l.1,a k • (⟪b k.2,b l.2⟫_ℂ • b k.1)⟫_ℂ = 0
  rw [inner_smul_right,inner_smul_right]
  by_cases h : l.1 = k.1
  · have hh : k.2 ≠ l.2 := fun he => hk (Prod.ext h.symm he)
    rw [(torusOperatorMode_orthonormal 1).inner_eq_zero hh,zero_mul,mul_zero]
  · rw [(torusOperatorMode_orthonormal 1).inner_eq_zero h,mul_zero,mul_zero]

/-- The two heat factors compensate for the H⁻¹⁶ weight. -/
def multiplier (r : ℝ) (k : Mode) : ℝ :=
  energy k ^ 8 * Real.exp (-(r^2/2) * (energy k + 1))

def C (r : ℝ) : ℝ := (Nat.factorial 8 : ℝ) * 2^8 / r^16

theorem Cpos (r : ℝ) : 0 ≤ C r := by
  unfold C
  positivity

theorem multiplier_nonneg (r : ℝ) (k : Mode) : 0 ≤ multiplier r k := by
  unfold multiplier
  positivity

theorem multiplier_le {r : ℝ} (hr : 0 < r) (k : Mode) : multiplier r k ≤ C r := by
  have he := zero_lt_one.trans_le (energy_ge k)
  let t := r^2/2 * energy k
  have ht : 0 ≤ t := by unfold t; positivity
  have h8 : t^8 * Real.exp (-t) ≤ (Nat.factorial 8 : ℝ) := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (Nat.factorial 8 : ℝ))).mp
      (Real.pow_div_factorial_le_exp t ht 8)
  have h : Real.exp (-(r^2/2) * (energy k + 1)) ≤ Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    unfold t
    nlinarith only [sq_nonneg r]
  unfold multiplier C
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ energy k ^ 8)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < r^16)]
  calc
    _ = (t^8 * Real.exp (-t)) * 2^8 := by unfold t; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h8 (by positivity)

theorem multiplier_factor (r : ℝ) (k : Mode) :
    multiplier r k * factor 16 k =
      freeHeatSymbol (r^2/2) (massiveFrequency 1 k.2) *
      freeHeatSymbol (r^2/2) (massiveFrequency 1 k.1) := by
  have he := zero_lt_one.trans_le (energy_ge k)
  have hf : factor 16 k = (energy k ^ 8)⁻¹ := by
    rw [factor,Real.rpow_neg he.le, ← show ((16 : ℕ) : ℝ) = 16 by norm_num,
      Real.rpow_natCast,show energy k ^ 16 = (energy k ^ 8)^2 by ring, ← inv_pow,
      Real.sqrt_sq (by positivity)]
  rw [multiplier,hf,mul_right_comm,mul_inv_cancel₀ (by positivity : energy k ^ 8 ≠ 0),
    one_mul,freeHeatSymbol,freeHeatSymbol,← Real.exp_add]
  congr 1
  change -(r^2/2) * (1 + frequency k.1 + frequency k.2 + 1) =
    -(r^2/2) * (1+frequency k.2) + -(r^2/2) * (1+frequency k.1)
  ring

def matrix (r : ℝ) (x : Fourier) (k : Mode) : ℂ := (multiplier r k : ℂ) * x k

private theorem matrix_dom {r : ℝ} (hr : 0 < r) (x : Fourier) (k : Mode) :
    ‖matrix r x k‖^2 ≤ C r ^ 2 * ‖x k‖^2 := by
  rw [matrix,norm_mul,Complex.norm_real,Real.norm_of_nonneg (multiplier_nonneg _ _),mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (multiplier_nonneg _ _) (multiplier_le hr k) 2) (sq_nonneg _)

private theorem square_sum (x : Fourier) : HasSum (fun k => ‖x k‖^2) (‖x‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

theorem matrix_summable {r : ℝ} (hr : 0 < r) (x : Fourier) :
    Summable (fun k => ‖matrix r x k‖^2) :=
  ((square_sum x).summable.mul_left (C r ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (matrix_dom hr x)

/-- The Hilbert-Schmidt estimate, squared, before symmetrization. -/
theorem hs_bound {r : ℝ} (hr : 0 < r) (x : Fourier) :
    ∑' k, ‖matrix r x k‖^2 ≤ (C r * ‖x‖)^2 := by
  rw [mul_pow]
  exact hasSum_le (matrix_dom hr x) (matrix_summable hr x).hasSum
    ((square_sum x).mul_left (C r ^ 2))

def Y (r : ℝ) (x : Fourier) : UnitTorusOperator := ∑' k, piece (matrix r x) k

theorem Y_entry {r : ℝ} (hr : 0 < r) (x : Fourier) (k : Mode) :
    torusOperatorKernelCoeff (Y r x) k.1 k.2 = matrix r x k :=
  entry_sum (matrix_summable hr x) k

theorem Y_norm {r : ℝ} (hr : 0 < r) (x : Fourier) : ‖Y r x‖ ≤ C r * ‖x‖ := by
  have h := matrix_summable hr x
  refine le_of_tendsto_of_tendsto' (sum_piece h).hasSum.norm h.hasSum.sqrt
    (finite_bound (matrix r x)) |>.trans ?_
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Cpos _) (norm_nonneg _),hs_bound hr x⟩

theorem Y_sub {r : ℝ} (hr : 0 < r) (x y : Fourier) : Y r x - Y r y = Y r (x-y) := by
  rw [Y,Y,Y, ← (sum_piece (matrix_summable hr x)).tsum_sub (sum_piece (matrix_summable hr y))]
  refine tsum_congr fun k => ?_
  simp only [piece,matrix,lp.coeFn_sub,Pi.sub_apply,mul_sub,sub_smul]

private theorem op_ext {S T : UnitTorusOperator}
    (h : ∀ k l, torusOperatorKernelCoeff S k l = torusOperatorKernelCoeff T k l) : S = T := by
  have hm (l : Grid 4) : S ((torusOperatorFourierBasis 1) l) =
      T ((torusOperatorFourierBasis 1) l) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      torusOperatorFourierBasis_apply,torusOperatorFourierBasis_apply]
    exact h k l
  apply ContinuousLinearMap.ext
  intro u
  have hu := (torusOperatorFourierBasis 1).hasSum_repr u
  refine (S.hasSum hu).unique ?_
  apply (T.hasSum hu).congr_fun
  intro k
  rw [map_smul,map_smul,hm]

private theorem adjoint_entry (R : UnitTorusOperator) (k l : Grid 4) :
    torusOperatorKernelCoeff R.adjoint k l = conj (torusOperatorKernelCoeff R l k) := by
  rw [torusOperatorKernelCoeff,torusOperatorKernelCoeff,
    ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]

/-- Symmetrization extends the readout from Hermitian kernels to the
whole Sobolev space without increasing the Lipschitz constant. -/
def X (r : ℝ) (x : Fourier) : UnitTorusOperator :=
  (1/2 : ℂ) • (Y r x + (Y r x).adjoint)

theorem selfAdjoint (r : ℝ) (x : Fourier) : (X r x).adjoint = X r x := by
  rw [X,map_smulₛₗ,map_add,ContinuousLinearMap.adjoint_adjoint,add_comm]
  simp [map_ofNat]

theorem realX (r : ℝ) (x : Fourier) (u : UnitTorusL2) : (⟪X r x u,u⟫_ℂ).im = 0 := by
  have h := ContinuousLinearMap.adjoint_inner_left (X r x) u u
  rw [selfAdjoint,← inner_conj_symm u (X r x u)] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

theorem smooth {r : ℝ} (hr : 0 < r) (x y : Fourier) :
    ‖X r x - X r y‖ ≤ C r * dist x y := by
  rw [X,X,← smul_sub,add_sub_add_comm,← map_sub,Y_sub hr,dist_eq_norm]
  refine (norm_smul_le _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_)
  rw [LinearIsometryEquiv.norm_map,norm_div,norm_one,RCLike.norm_two]
  linarith only [Y_norm hr (x-y)]

theorem X_hermitian {r : ℝ} (hr : 0 < r) {x : Fourier}
    (hx : ∀ k l : Grid 4, x (l,k) = conj (x (k,l))) : X r x = Y r x := by
  have h : (Y r x).adjoint = Y r x := by
    apply op_ext
    intro k l
    have he : multiplier r (l,k) = multiplier r (k,l) := by
      simp only [multiplier,energy,add_right_comm (1 : ℝ) (frequency l) (frequency k)]
    rw [adjoint_entry,Y_entry hr x (l,k),Y_entry hr x (k,l),matrix,matrix,he,hx k l,
      map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [X,h,← two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul]

theorem X_entry {r : ℝ} (hr : 0 < r) {x : Fourier}
    (hx : ∀ k l : Grid 4, x (l,k) = conj (x (k,l))) (k : Mode) :
    torusOperatorKernelCoeff (X r x) k.1 k.2 = matrix r x k := by
  rw [X_hermitian hr hx,Y_entry hr]

private theorem heat_mode {r : ℝ} (hr : 0 < r) (k : Grid 4) :
    massiveHeat 1 (r^2/2) (half_pos (sq_pos_of_pos hr)) (b k) =
      (freeHeatSymbol (r^2/2) (massiveFrequency 1 k) : ℂ) • b k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [massiveHeat_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : l = k
  · rw [h]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero h,mul_zero,mul_zero]

/-- For all bounded operators the unsymmetrized matrix has the two
actual massive heat factors of the fixed-mass model. -/
theorem Y_kernel16 {r : ℝ} (hr : 0 < r) (R : UnitTorusOperator) :
    let P := massiveHeat 1 (r^2/2) (half_pos (sq_pos_of_pos hr))
    Y r (kernel16 R) = P * R * P := by
  intro P
  apply op_ext
  intro k l
  rw [Y_entry hr _ (k,l),matrix,kernel16_apply,← mul_assoc,← Complex.ofReal_mul,
    multiplier_factor,Complex.ofReal_mul,mul_assoc]
  have he := massiveHeat_repr (m := 1) (half_pos (sq_pos_of_pos hr)) (R (b l)) k
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply] at he
  change _ = ⟪b k,P (R (P (b l)))⟫_ℂ
  unfold P
  rw [heat_mode hr, map_smul, map_smul, inner_smul_right, he]
  rfl

/-- On the physical self-adjoint inverses the bounded extension is
exactly the operator used by the resolvent identity in the readout. -/
theorem X_kernel16 {r : ℝ} (hr : 0 < r) (R : UnitTorusOperator) (hR : R.adjoint = R) :
    let P := massiveHeat 1 (r^2/2) (half_pos (sq_pos_of_pos hr))
    X r (kernel16 R) = P * R * P := by
  refine (X_hermitian hr ?_).trans (Y_kernel16 hr R)
  intro k l
  have he : factor 16 (l,k) = factor 16 (k,l) := by
    simp only [factor,energy,add_right_comm (1 : ℝ) (frequency l) (frequency k)]
  rw [kernel16_apply,kernel16_apply,he,map_mul,Complex.conj_ofReal,← adjoint_entry,hR]

/-- On the good event, comparing two inverses directly in operator norm
avoids paying the Sobolev smoothing constant in the readout error. -/
theorem good {r : ℝ} (hr : 0 < r) {A R : UnitTorusOperator} {δ : ℝ}
    (hA : A.adjoint = A) (hR : R.adjoint = R) (hδ : ‖A - R‖ ≤ δ) :
    let P := massiveHeat 1 (r^2/2) (half_pos (sq_pos_of_pos hr))
    (∀ u, (⟪(P*R*P) u,u⟫_ℂ).im = 0) ∧ ‖X r (kernel16 A) - P*R*P‖ ≤ δ := by
  intro P
  have hp : ‖P‖ ≤ 1 :=
    (massiveHeat_norm_le _).trans (freeHeatSymbol_le_one (by positivity) zero_le_one)
  constructor
  · intro u
    rw [← X_kernel16 hr R hR]
    exact realX _ _ _
  rw [X_kernel16 hr A hA,← sub_mul,← mul_sub]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hδ)

end Critical.ReadoutHeat

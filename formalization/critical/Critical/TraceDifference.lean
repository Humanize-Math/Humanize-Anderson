import Critical.Nuclear
import Critical.TraceOverlap

/-!
# Projected trace differences at damping one, §6

Both resolvents are tested against the same finite Fourier projection.
Their eigenbases may be unrelated. Only the difference of the two
resolvents is assumed nuclear.
-/
noncomputable section
namespace Critical.TraceDifference
open PAM4D FixedMass Finset ShortTest
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {v w : LowProject.Basis} {e f : ℕ → ℝ} {R S : UnitTorusOperator}

theorem diagonal {T : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    (mem : ∀ j, v j ∈ UnitTorusDomain)
    (eig : ∀ j, T ⟨v j,mem j⟩ = (e j : ℂ) • v j)
    (hi : ∀ x : UnitTorusDomain, R (T x - Complex.I • (x : UnitTorusL2)) = (x : UnitTorusL2))
    (j : ℕ) : R (v j) = ((e j:ℂ)-Complex.I)⁻¹ • v j := by
  have hn : (e j:ℂ)-Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
  have h := hi ⟨v j,mem j⟩
  change R (T ⟨v j,mem j⟩ - Complex.I • v j) = v j at h
  rw [eig,← sub_smul,map_smul] at h
  exact (eq_inv_smul_iff₀ hn).mpr h

def projected (I : Finset (Grid 4)) (J : UnitTorusOperator) : ℝ :=
  ∑ k ∈ I, (⟪torusOperatorMode 1 k, J (torusOperatorMode 1 k)⟫_ℂ).im

private theorem scalar (z : ℂ) (t : ℝ) :
    (conj z * (((t:ℂ)-Complex.I)⁻¹ * z)).im = ‖z‖^2 * (1+t^2)⁻¹ := by
  rw [mul_left_comm,mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,Complex.inv_im]
  simp only [Complex.normSq_apply,Complex.sub_im,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,Complex.I_re,sub_zero,zero_sub,neg_neg,neg_mul_neg,
    one_mul,one_div,mul_comm _ (‖z‖^2),← sq,add_comm,neg_sq,one_pow]

/-- Diagonal matrix element, expanded in the resolvent's own basis. -/
theorem element (hR : ∀ j, R (v j) = ((e j:ℂ)-Complex.I)⁻¹ • v j)
    (x : UnitTorusL2) :
    HasSum (fun j => ‖⟪x,v j⟫_ℂ‖^2 * (1+e j^2)⁻¹) (⟪x,R x⟫_ℂ).im := by
  have h := Complex.imCLM.hasSum
    ((innerSL ℂ x).hasSum (R.hasSum (v.hasSum_repr x)))
  apply h.congr_fun
  intro j
  symm
  change (⟪x,R (v.repr x j • v j)⟫_ℂ).im = _
  rw [map_smul,hR,HilbertBasis.repr_apply_apply,inner_smul_right,inner_smul_right,
    ← inner_conj_symm (v j) x]
  exact scalar _ _

theorem spectral (N : ℝ) (hR : ∀ j, R (v j) = ((e j:ℂ)-Complex.I)⁻¹ • v j) :
    TraceOverlap.trace N v e = projected (LowProject.modes (Real.exp (40*N))) R := by
  let g (k : Grid 4) (j : ℕ) :=
    ‖⟪torusOperatorMode 1 k, v j⟫_ℂ‖^2 * (1+e j^2)⁻¹
  have h : HasSum (fun j => ∑ k ∈ LowProject.modes (Real.exp (40*N)), g k j)
      (projected (LowProject.modes (Real.exp (40*N))) R) :=
    hasSum_sum (fun k _ => element hR (torusOperatorMode 1 k))
  simpa only [TraceOverlap.trace,LowProject.weight,LowProject.projection,sum_mul,g]
    using h.tsum_eq

variable (I : Finset (Grid 4))

theorem projected_sub (J K : UnitTorusOperator) :
    projected I (J-K) = projected I J - projected I K := by
  simp only [projected, ContinuousLinearMap.sub_apply,inner_sub_right,
    Complex.sub_im,sum_sub_distrib]

private theorem projected_norm (J : UnitTorusOperator) :
    |projected I J| ≤ (I.card:ℝ)*‖J‖ := by
  unfold projected
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k _ => ?_
  refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] using
    J.le_opNorm (torusOperatorMode 1 k)

/-- A unit rank-one term costs at most one by Bessel on the fixed
Fourier projection. There is no rank factor in this bound. -/
theorem projected_rank {u z : UnitTorusL2} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    |projected I (rank u z)| ≤ 1 := by
  let b := torusOperatorMode 1
  have h (k : Grid 4) (_ : k ∈ I) :
      |(⟪b k, rank u z (b k)⟫_ℂ).im| ≤
        (‖⟪b k,u⟫_ℂ‖^2 + ‖⟪b k,z⟫_ℂ‖^2)/2 := by
    change |(⟪b k,⟪z,b k⟫_ℂ • u⟫_ℂ).im| ≤ _
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [inner_smul_right,norm_mul,norm_inner_symm z]
    nlinarith [sq_nonneg (‖⟪b k,u⟫_ℂ‖ - ‖⟪b k,z⟫_ℂ‖)]
  have hb (x : UnitTorusL2) (hx : ‖x‖ = 1) : ∑ k ∈ I, ‖⟪b k,x⟫_ℂ‖^2 ≤ 1 := by
    refine ((torusOperatorMode_orthonormal 1).sum_inner_products_le x).trans ?_
    rw [hx,one_pow]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← sum_div,sum_add_distrib]
  linarith only [hb u hu,hb z hz]

private theorem projected_sum {n : ℕ} (u z : ℕ → UnitTorusL2) (a : ℕ → ℝ)
    (ha : ∀ i ∈ range n, ‖u i‖ = 1 ∧ ‖z i‖ = 1 ∧ 0 ≤ a i) :
    |projected I (∑ i ∈ range n, a i • rank (u i) (z i))| ≤ ∑ i ∈ range n, a i := by
  have he : projected I (∑ i ∈ range n, a i • rank (u i) (z i)) =
      ∑ i ∈ range n, a i * projected I (rank (u i) (z i)) := by
    simp only [projected,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      inner_sum,inner_smul_right_eq_smul,Complex.im_sum,Complex.smul_im,smul_eq_mul,mul_sum]
    rw [sum_comm]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_of_nonneg (ha i hi).2.2]
  exact mul_le_of_le_one_right (ha i hi).2.2 (projected_rank I (ha i hi).1 (ha i hi).2.1)

/-- The operator norm remainder may be made as small as needed after
the projection has been fixed. -/
theorem projected_le {J : UnitTorusOperator} (h : Nuclear J) :
    |projected I J| ≤ nuc J := by
  by_contra! hlt
  let ε := (|projected I J| - nuc J)/((I.card:ℝ)+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have he : ε*((I.card:ℝ)+1) = |projected I J|-nuc J :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,u,z,a,ha,hs,hb⟩ := h.tail ε hε
  let T := ∑ i ∈ range n, a i • rank (u i) (z i)
  have ht : |projected I T| ≤ nuc J := (projected_sum I u z a ha).trans hs
  have hd := (projected_norm I (J-T)).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg I.card))
  rw [projected_sub] at hd
  linarith only [abs_sub_abs_le_abs_sub (projected I J) (projected I T),ht,hd,he,hε]

/-- Trace comparison for a single insertion, at damping one. -/
theorem bound (N : ℝ)
    (hR : ∀ j, R (v j) = ((e j:ℂ)-Complex.I)⁻¹ • v j)
    (hS : ∀ j, S (w j) = ((f j:ℂ)-Complex.I)⁻¹ • w j)
    (h : Nuclear (R-S)) :
    |TraceOverlap.trace N v e - TraceOverlap.trace N w f| ≤ nuc (R-S) := by
  rw [spectral N hR,spectral N hS,← projected_sub]
  exact projected_le _ h

end Critical.TraceDifference

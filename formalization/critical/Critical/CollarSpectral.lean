import Critical.SeedWeight

/-! Spectral separation at the refreshed reference. Only the low
modes enter the local trace. The high modes use one Parseval bound. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ENNReal
open Seed

private theorem parseval (e : LowProject.Basis) (u : UnitTorusL2) :
    HasSum (fun j => ‖⟪e j,u⟫_ℂ‖^2) (‖u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] using
    lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (e.repr u)

theorem split_sum (e : LowProject.Basis) (s : Finset ℕ) {ρ : ℝ} (a : ℕ → ℂ)
    (hp : ‖P‖ ≤ 1) (hr : ∀ j, R (e j) = a j • e j)
    (hh : ∀ j, j ∉ s → ‖a j‖ ≤ ρ) (f : UnitTorusL2) :
    ‖(P*R).adjoint f‖^2 ≤
      ((∑ j ∈ s, ‖P (R (e j))‖^2)+ρ^2)*‖f‖^2 := by
  let g := P.adjoint f
  have hg : ‖g‖ ≤ ‖f‖ := (P.adjoint.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((ContinuousLinearMap.adjoint.norm_map P).le.trans hp))
  let v (j : ℕ) := ‖P (R (e j))‖^2*‖f‖^2
  have hv : HasSum (fun j => if j ∈ s then v j else 0) (∑ j ∈ s, v j) := by
    have hz : (∑ j ∈ s, if j ∈ s then v j else 0) = ∑ j ∈ s, v j :=
      Finset.sum_congr rfl fun j hj => if_pos hj
    rw [← hz]
    exact hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
  have hc := hv.add ((parseval e g).mul_left (ρ^2))
  refine (hasSum_le ?_ (parseval e ((P*R).adjoint f)) hc).trans ?_
  · intro j
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.mul_apply]
    by_cases hj : j ∈ s
    · simp only [Pi.add_apply,if_pos hj]
      exact le_add_of_le_of_nonneg
        ((pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq
          (mul_pow _ _ 2)) (by positivity)
    · simp only [Pi.add_apply,if_neg hj,zero_add]
      rw [← ContinuousLinearMap.adjoint_inner_right,hr,inner_smul_left,norm_mul,Complex.norm_conj,
        mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hh j hj) 2)
        (sq_nonneg _)
  · rw [add_mul,Finset.sum_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) hg 2) (sq_nonneg _))

theorem sup (e : LowProject.Basis) (s : Finset ℕ) {ρ : ℝ} (a : ℕ → ℂ)
    (hp : ‖P‖ ≤ 1) (hr : ∀ j, R (e j) = a j • e j)
    (hh : ∀ j, j ∉ s → ‖a j‖ ≤ ρ) :
    ‖P*R‖ ≤ Real.sqrt ((∑ j ∈ s, ‖P (R (e j))‖^2)+ρ^2) := by
  rw [← ContinuousLinearMap.adjoint.norm_map (P*R)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact split_sum e s a hp hr hh f

end Critical.Collar

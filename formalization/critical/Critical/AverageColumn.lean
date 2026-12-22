import Critical.CubeRank

/-! Passing from a column estimate to operator norm requires no
factor depending on the number of frequencies. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

theorem op_norm {T : UnitTorusOperator} {D : ℝ} (hd : 0 ≤ D)
    (h : ColumnBound Cube.basis T (D^2)) : ‖T‖ ≤ D := by
  let e := Cube.basis
  refine ContinuousLinearMap.opNorm_le_bound _ hd fun f => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
  have hh := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (e.repr (T f))
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply,← ContinuousLinearMap.adjoint_inner_left] at hh
  refine hasSum_le_of_sum_le hh fun s => ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.adjoint s) (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq (mul_pow _ _ 2)

private theorem convert_error {T : UnitTorusOperator} {K n : ℝ}
    (h : ColumnBound Cube.basis T (Real.exp (-(2*K)*n))) :
    ‖T‖ ≤ Real.exp (-K*n) := by
  apply op_norm (Real.exp_pos _).le
  rwa [sq (Real.exp _),← Real.exp_add,show -K*n + -K*n = -(2*K)*n by ring]

theorem low_dim (C K : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {R : ℝ} {T : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts T z R → 0 ≤ R →
        R ≤ C*n^3*w → ∀ a : RealAxis.HeatSymbol,
          ∃ S : Submodule ℂ UnitTorusL2, ∃ _ : FiniteDimensional ℂ S,
            (Module.finrank ℂ S:ℝ) ≤ n^24 ∧ ∃ V : UnitTorusOperator,
              (∀ f, V f ∈ S) ∧ ‖T * (w^2 • Screen.corr a (w^2)) - V‖ ≤ Real.exp (-K*n) := by
  filter_upwards [Cube.screen_rank C (2*K) hC] with n hn
  intro w hl hu R T z hT hR hr a
  obtain ⟨e⟩ := hn w hl hu hT hR hr a
  exact ⟨e.S,e.finite,e.rank,e.K,e.range,convert_error e.error⟩

end Critical.LocalAverage

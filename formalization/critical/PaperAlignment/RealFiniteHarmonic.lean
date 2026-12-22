import PaperAlignment.RealFiniteScalar

/-! A primitive for the logarithmic moment of a beta density. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Layer
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 420000

def primitives (n : ℕ) (y : ℝ) :=
  (1-y^n) * Real.log (1-y) + ∑ j ∈ Finset.range n, y^(j+1) / ((j:ℝ)+1)

theorem primitives_geom (n : ℕ) (y : ℝ) :
    1-y^n = (∑ j ∈ Finset.range n, y^j) * (1-y) := by
  rw [← neg_sub y 1,mul_neg,geom_sum_mul,neg_sub]

theorem primitives_cont (n : ℕ) : Continuous (primitives n) := by
  have hh : Continuous (fun y : ℝ => (1-y) * Real.log (1-y)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have he (y : ℝ) : primitives n y =
      (∑ j ∈ Finset.range n, y^j) * ((1-y) * Real.log (1-y)) +
      ∑ j ∈ Finset.range n, y^(j+1) / ((j:ℝ)+1) := by
    rw [primitives,primitives_geom,mul_assoc]
  simp_rw [show primitives n = _ from funext he]
  exact (Continuous.mul (by fun_prop) hh).add (by fun_prop)

theorem primitives_deriv (n : ℕ) {y : ℝ} (hy : y < 1) :
    HasDerivAt (primitives n) (-((n:ℝ)*y^(n-1)) * Real.log (1-y)) y := by
  have hd : HasDerivAt (fun z : ℝ =>
      ∑ j ∈ Finset.range n, z^(j+1) / ((j:ℝ)+1))
      (∑ j ∈ Finset.range n, y^j) y := by
    refine HasDerivAt.sum (fun j _ => ?_)
    convert ((hasDerivAt_pow (j+1) y).div_const ((j:ℝ)+1)) using 1
    rw [Nat.add_sub_cancel,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]
  have he := (((hasDerivAt_pow n y).const_sub (1:ℝ)).mul
    (((hasDerivAt_id' y).const_sub 1).log (sub_pos.mpr hy).ne')).add hd
  convert he using 1
  dsimp
  rw [primitives_geom n y]
  field_simp [(sub_pos.mpr hy).ne']

end Critical.TwoLoop.Return.FinitePart.Layer
end

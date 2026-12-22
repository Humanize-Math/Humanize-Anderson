import Critical.SeedPaint

/-! Exponential approximation with a geometric remainder. Enlarging
the argument by a fixed factor avoids a Stirling formula. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

def poly (m : ℕ) (z : ℂ) := ∑ j : Fin m, z^j.val / (j.val.factorial:ℂ)

theorem scalar (m : ℕ) (z : ℂ) {u : ℝ} (h : ‖z‖ ≤ u) :
    ‖Complex.exp z - poly m z‖ ≤ Real.exp (2*u) / 2^m := by
  have hu := (norm_nonneg _).trans h
  have hx := (hasSum_nat_add_iff' m).mpr (NormedSpace.expSeries_div_hasSum_exp ℂ z)
  have hy := (hasSum_nat_add_iff' m).mpr (NormedSpace.expSeries_div_hasSum_exp ℝ (2*u))
  rw [← Complex.exp_eq_exp_ℂ] at hx
  rw [← Real.exp_eq_exp_ℝ] at hy
  rw [show poly m z = ∑ i ∈ Finset.range m, z^i / (i.factorial:ℂ) from
    Fin.sum_univ_eq_sum_range (fun i => z^i / (i.factorial:ℂ)) m]
  refine (hx.norm_le_of_bounded (hy.div_const (2^m)) ?_).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity))
      (by positivity))
  intro i
  rw [norm_div,norm_pow,Complex.norm_natCast,div_right_comm,mul_pow,pow_add (2:ℝ),
    mul_right_comm (2^i),mul_div_cancel_right₀ _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h (i+m)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem products {x y : Fin 4 → ℂ} {ε : ℝ}
    (hx : ∀ i, ‖x i‖ = 1) (he : ∀ i, ‖x i-y i‖ ≤ ε) (hu : ε ≤ 1) :
    ‖(∏ i, x i) - ∏ i, y i‖ ≤ ε*16 := by
  have hp := (norm_nonneg _).trans (he 0)
  have hy (i) : ‖y i‖ ≤ 2 := by
    linarith only [norm_sub_norm_le (y i) (x i),hx i,hu,show ‖y i-x i‖ ≤ ε by
      rw [norm_sub_rev]; exact he i]
  suffices hh : ∀ s : Finset (Fin 4),
      ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ ε*2^s.card by
    convert hh Finset.univ using 2; norm_num
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert i s hi ih =>
    have hb : ‖∏ i ∈ s, y i‖ ≤ (2:ℝ)^s.card := by
      rw [norm_prod,← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hy j)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,pow_succ,
      show x i * (∏ j ∈ s, x j) - y i * ∏ j ∈ s, y j =
        x i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) + (x i - y i) * ∏ j ∈ s, y j by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,hx,one_mul,← mul_assoc,mul_two]
    exact add_le_add ih (mul_le_mul (he i) hb (norm_nonneg _) hp)

end Critical.Cube

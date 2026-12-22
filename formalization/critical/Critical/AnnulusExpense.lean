import Critical.AnnulusRawCost

/-! A coarse expense bound from the size, coefficients, and individual local energies. -/
noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace
local instance annularExpenseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω H : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1

namespace Motion
variable {Γ I : Type} [MeasurableSpace Γ] (b : Motion Ω Γ I H)
  {ρ : Measure Γ} [IsFiniteMeasure ρ]


private theorem angular_constant {A : ℝ} (hA : 1 ≤ A) : 2*(1+Turn.stop^2) ≤ Real.exp (4*A) := by
  have hp : Turn.stop ≤ 2 := by unfold Turn.stop;linarith only [Real.pi_le_four]
  have hh : 2 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hA]
  calc
    _ ≤ 2*(1+2^2) := by gcongr; exact Turn.stop_nonneg
    _ ≤ (2:ℝ)^4 := by norm_num
    _ ≤ (Real.exp A)^4 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul];norm_num

omit [MeasurableSpace Γ] in
theorem expense_bound {A : ℝ} (hA : 1 ≤ A) (t : Γ)
    (hn : ((b.active t).card:ℝ) ≤ Real.exp (8*A))
    (hw : ∀ p ∈ b.active t, |b.weight t p.1 p.2/b.denom t p.1| ≤ Real.exp (4*A))
    (he : ∀ p ∈ b.active t, (∫ z, b.localY t p.1 z^2 ∂μ) ≤ Real.exp (20*A)) :
    b.expense μ t ≤ Real.exp (48*A) := by
  have hp (p) (ht : p ∈ b.active t) : b.amount μ t p ≤ Real.exp (32*A) := by
    have hc : (-b.weight t p.1 p.2/b.denom t p.1)^2 ≤ Real.exp (8*A) := by
      rw [neg_div,neg_sq,← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hw p ht) 2).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold amount
    refine (mul_le_mul (mul_le_mul (angular_constant hA) hc (sq_nonneg _)
      (Real.exp_pos _).le) (he p ht) (integral_nonneg (fun _ => sq_nonneg _))
      (by positivity)).trans_eq ?_
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hs := Finset.sum_le_sum hp
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  unfold expense
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul hn (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

omit [IsFiniteMeasure ρ] in
theorem price_bound {A : ℝ} (hr : ρ.real univ ≤ Real.exp (2*A)) :
    ρ.real univ * (ρ.real univ * Real.exp (48*A)) ≤ Real.exp (52*A) := by
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le)
    (mul_nonneg measureReal_nonneg (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end Motion
end Critical.Tangent


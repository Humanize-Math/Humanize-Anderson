import PaperAlignment.WavePriceEntry

/-! Costs for the ten diagonal differences and nonlinear determinant. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000


def differencePrice (j k : ℕ) :=
  diagPrice j k 0 + ∑ p ∈ directions, diagPrice j k p

theorem member_price {j k : ℕ} {p : Grid 4} (hp : p ∈ directions) :
    diagPrice j k 0 + diagPrice j k p ≤ differencePrice j k :=
  add_le_add le_rfl (Finset.single_le_sum (f := diagPrice j k)
    (fun z _ => (abs_nonneg _).trans ((diag_priced j k z).bound 0)) hp)

theorem tensor_bound (j k : ℕ) (x : Fourier) (i l : Fin 4) :
    |tensor j k x i l| ≤ 1 + differencePrice j k := by
  let f := fun p => diag j k 0 x-diag j k p x
  have hh (p) (hp : p ∈ directions) :
      |f p - coord 1 p| ≤ differencePrice j k := by
    have hh : coord 1 p = 0 := by simp [coord]
    rw [hh, sub_zero]
    exact (abs_sub _ _).trans ((add_le_add ((diag_priced j k 0).bound x)
      ((diag_priced j k p).bound x)).trans (member_price hp))
  have h := reconstruct_error (fun z => hh _ (mem_one z))
    (fun z w ho => hh _ (mem_pair z w ho)) i l
  rw [reconstruct_exact (by intros; simp [Matrix.one_apply,eq_comm])] at h
  have hI : |(1 : Four) i l| ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
  rw [add_comm]
  have h' := abs_sub_le (tensor j k x i l) ((1 : Four) i l) 0
  rw [sub_zero,sub_zero] at h'
  exact h'.trans (add_le_add h hI)

theorem tensor_price (j k : ℕ) (x y : Fourier) (i l : Fin 4) :
    |tensor j k x i l - tensor j k y i l| ≤ differencePrice j k * dist x y := by
  have hh (p) (hp : p ∈ directions) :
      |(diag j k 0 x-diag j k p x)-(diag j k 0 y-diag j k p y)| ≤
        differencePrice j k * dist x y := by
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add ((diag_priced j k 0).lip x y)
      ((diag_priced j k p).lip x y)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (member_price hp) dist_nonneg
  exact reconstruct_error (f := fun p => diag j k 0 x - diag j k p x)
    (g := fun p => diag j k 0 y - diag j k p y)
    (fun z => hh _ (mem_one z)) (fun z w h => hh _ (mem_pair z w h)) i l

def densityPrice (j k : ℕ) :=
  96*(1+differencePrice j k)^3 * differencePrice j k

theorem density_price (j k : ℕ) (x y : Fourier) :
    |density j k x - density j k y| ≤ densityPrice j k * dist x y := by
  unfold densityPrice
  rw [mul_assoc]
  exact (capRoot_lip (tensor j k x).det (tensor j k y).det).trans
    (Shield.Reset.Comparison.determinant_difference (tensor_bound j k x)
      (tensor_bound j k y) (tensor_price j k x y))

end Critical.Waves

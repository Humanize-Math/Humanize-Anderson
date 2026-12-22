import Critical.TransitArcScalarHolder

noncomputable section
namespace Critical.Tangent.Cubic.Ordered.Mixed
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Classical
set_option maxHeartbeats 370000

variable {ι : Type} [Fintype ι]

theorem eight (hn : Fintype.card ι ≤ 6) : Admissible (fun _ : ι => 8) := by
  refine ⟨fun _ => by decide,?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  norm_num
  linarith only [show (Fintype.card ι : ℝ) ≤ 6 by exact_mod_cast hn]

def choose [DecidableEq ι] (i j : ι) : ℕ := if j = i then 4 else 8

theorem marked [DecidableEq ι] (hn : Fintype.card ι ≤ 6) (i : ι) : Admissible (choose i) := by
  refine ⟨fun j => by unfold choose; split <;> decide,?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, (choose i j : ℝ)⁻¹ =
      ∑ _j ∈ Finset.univ.erase i, (8 : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [choose,if_neg (Finset.ne_of_mem_erase hj)]
    norm_num
  rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,choose,if_pos rfl]
  norm_num
  have hc : ((Fintype.card ι-1:ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show Fintype.card ι-1 ≤ 5 by omega)
  linarith only [hc]

end Critical.Tangent.Cubic.Ordered.Mixed

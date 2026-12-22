import Critical.LoopWave

/-! The four directions on the diagonal and the six mixed
directions have a common bound for their squared frequency. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}

def axis (i : Fin 4) : I := Pi.single i 1
def unit := (2*Real.pi)^2

theorem unit_range : 1 ≤ unit ∧ unit ≤ 64 := by
  unfold unit
  exact ⟨by nlinarith only [Real.two_le_pi],
    by nlinarith only [Real.pi_pos,Real.pi_le_four]⟩

theorem freq_axis (i j : Fin 4) :
    periodicFrequency 1 (axis i) j = if j=i then 2*Real.pi else 0 := by
  by_cases h : j=i <;> simp [h,axis,periodicFrequency,gridPoint,Pi.single_apply]

theorem freq_sq (i : Fin 4) : squareSum (periodicFrequency 1 (axis i)) = unit := by
  simp [squareSum,freq_axis,ite_pow,unit]

theorem freq_two {i j : Fin 4} (h : i ≠ j) :
    squareSum (periodicFrequency 1 (axis i+axis j)) = 2*unit := by
  have he (l : Fin 4) : periodicFrequency 1 (axis i+axis j) l ^2 =
      periodicFrequency 1 (axis i) l ^2 + periodicFrequency 1 (axis j) l ^2 := by
    have hh : periodicFrequency 1 (axis i+axis j) l =
        periodicFrequency 1 (axis i) l + periodicFrequency 1 (axis j) l := by
      simp [periodicFrequency,gridPoint,mul_add]
    rw [hh,freq_axis,freq_axis]
    by_cases hl : l=i
    · simp [hl,h]
    simp [hl]
  simp only [squareSum,he,Finset.sum_add_distrib]
  exact (congrArg₂ (·+·) (freq_sq i) (freq_sq j)).trans (two_mul _).symm

theorem lin_one (v : X) (i : Fin 4) :
    linear 1 v (periodicFrequency 1 (axis i)) = 2*(2*Real.pi)*v i := by
  have he : linear 1 v (periodicFrequency 1 (axis i)) =
      ∑ j : Fin 4, (v j * periodicFrequency 1 (axis i) j +
        periodicFrequency 1 (axis i) j * v j) := by
    simp [linear,Matrix.one_apply,ite_mul]
  rw [he,Finset.sum_eq_single i]
  · rw [freq_axis,if_pos rfl]
    ring
  · intro j _ hj
    simp only [freq_axis,if_neg hj,zero_mul,mul_zero,add_zero]
  simp

theorem diagonal_main (k : I) (t : ℝ) :
    ∑ i : Fin 4, main k (axis i) t =
      unit*(8*t-4*t^2*squareSum (periodicFrequency 1 k))*freeHeatSymbol t (massiveFrequency 1 k) := by
  simp only [main,curvature,matrixForm_one,freq_sq,lin_one,matrixSymbol_one,← Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_pow,← Finset.mul_sum]
  unfold squareSum unit freeHeatSymbol
  rw [neg_mul]
  ring

end Critical.TwoLoop.Return.Difference

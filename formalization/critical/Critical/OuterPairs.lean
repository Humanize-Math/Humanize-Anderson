import Critical.OuterEnergy
import Critical.StayReflect

/-! Pairing estimate for a centered product of the original Gaussian
Fourier coefficients. The square sum retains one true mode variance.
In particular its high frequency part has finite mass. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Finset
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {U : Ω → UnitTorusL2}
  {A B : ℝ} {a : Setup Ω}

def twoPairs (V : Grid 4 → ℝ) (l i j : Grid 4) :=
  V i * V (l-i) * ((if i = j then 1 else 0) + (if i = l-j then 1 else 0 : ℝ))

theorem Energy.pair_sum (h : Energy Q U a.i.ε A B) (hL : 1 ≤ a.i.length)
    (l : Grid 4) (t : Finset (Grid 4)) :
    ∑ i ∈ t, ∑ j ∈ t, a.coeff i * a.coeff j * twoPairs (power Q U) l i j ≤
      2*B*Energy.allowance a.i.length A B := by
  let V := power Q U
  let x (i : Grid 4) := a.coeff i * Real.sqrt (V i * V (l-i))
  have hv (i) : 0 ≤ V i := power_nonneg _
  have hx (i) : (x i)^2 = (a.coeff i)^2 * (V i * V (l-i)) := by
    rw [show (x i)^2 = _ from mul_pow _ _ 2,Real.sq_sqrt (mul_nonneg (hv _) (hv _))]
  have hh : ∑ i ∈ t, (x i)^2 ≤ B*Energy.allowance a.i.length A B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.square hL t) h.uniform)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hx,← mul_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_left (h.modes.bound _) (mul_nonneg (sq_nonneg _) (hv _))
  have hs (i j) : a.coeff i*a.coeff j*twoPairs V l i j =
      x i*x j*(if i = j then 1 else 0 : ℝ) + x i*x j*(if i = l-j then 1 else 0 : ℝ) := by
    rw [twoPairs,← mul_assoc,mul_add]
    by_cases he : i = j
    · subst j
      rw [← sq (x i),hx]
      ring
    by_cases hr : i = l-j
    · have he' : l-i = j := by rw [hr,sub_sub_cancel]
      have hq : V j * V (l-j) = V i * V (l-i) := by rw [he',← hr,mul_comm]
      rw [if_neg he,if_pos hr]
      simp only [x,hq,mul_zero,zero_add,mul_one]
      rw [mul_mul_mul_comm (a.coeff i) _ (a.coeff j),
        Real.mul_self_sqrt (mul_nonneg (hv _) (hv _))]
    · simp [he,hr]
  have h₁ := (involution_bound x t id (fun _ => rfl)).trans hh
  have h₂ := (involution_bound x t (fun j => l-j) (fun j => sub_sub_cancel l j)).trans hh
  change (∑ i ∈ t, ∑ j ∈ t, a.coeff i*a.coeff j*twoPairs V l i j) ≤ _
  simp only [hs,sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Critical.Trajectory.FirstContact.Outer

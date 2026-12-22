import Critical.LoopGaussian
import Critical.LoopRelative

/-! Quadratic interpolation of the exact matrix symbols
at every pair of Fourier shifts on the unit torus. -/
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

def linear (Q : KineticMatrix) (v w : X) :=
  ∑ i, ∑ j, Q i j * (v i*w j + w i*v j)

theorem interpolate (Q : KineticMatrix) (v w : X) (t u : ℝ) :
    poly (t*(1+matrixForm Q v)) (t*linear Q v w) (t*matrixForm Q w) u =
      t*(1+matrixForm Q (v+u • w)) := by
  have he : matrixForm Q (v+u • w) = matrixForm Q v+linear Q v w*u+matrixForm Q w*u^2 := by
    simp only [matrixForm,linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he,poly]
  ring

theorem form_estimate (ht : 0 ≤ t) (he : 0 ≤ η) (hQ : matrixCube Q η) (v : X) (r : ℝ)
    (hr : 0 ≤ r) : |t*(r+matrixForm Q v) - t*(r+matrixForm 1 v)| ≤
      4*η*(t*(r+matrixForm 1 v)) := by
  rw [← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (matrixForm_change (G := Q) (H := 1) he hQ v) ht).trans ?_
  rw [matrixForm_one,mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) ht)
    (by positivity)

theorem near_form (ht : 0 ≤ t) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (v w : X) : Near η (t*(1+matrixForm Q v)) (t*linear Q v w) (t*matrixForm Q w)
      (t*(1+matrixForm 1 v)) (t*linear 1 v w) (t*matrixForm 1 w) := by
  refine ⟨he,hu,?_,?_,?_,?_⟩
  · intro u
    rw [interpolate,matrixForm_one]
    exact mul_nonneg ht (add_nonneg zero_le_one (squareSum_nonneg _))
  · rw [matrixForm_one]
    exact mul_nonneg ht (squareSum_nonneg _)
  · simpa only [zero_add] using form_estimate ht he hQ w 0 le_rfl
  intro u
  rw [interpolate,interpolate]
  exact form_estimate ht he hQ _ 1 zero_le_one

end Critical.TwoLoop.Return.Difference

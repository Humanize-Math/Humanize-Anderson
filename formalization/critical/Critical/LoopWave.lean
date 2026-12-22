import Critical.LoopInterpolate
import Critical.LoopCost

/-! The estimates on the actual torus Fourier symbols. The two
opposite shifts occur together before integration in heat time. -/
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

def heat (Q : KineticMatrix) (k d : I) (t : ℝ) :=
  2*freeHeatSymbol t (matrixSymbol Q k) - freeHeatSymbol t (matrixSymbol Q (k+d)) -
    freeHeatSymbol t (matrixSymbol Q (k-d))

def main (k d : I) (t : ℝ) :=
  curvature (t*matrixSymbol 1 k) (t*linear 1 (periodicFrequency 1 k) (periodicFrequency 1 d))
    (t*matrixForm 1 (periodicFrequency 1 d))

theorem heat_eq (Q : KineticMatrix) (k d : I) (t : ℝ) :
    heat Q k d t = centered (t*matrixSymbol Q k)
      (t*linear Q (periodicFrequency 1 k) (periodicFrequency 1 d))
      (t*matrixForm Q (periodicFrequency 1 d)) := by
  let v := periodicFrequency 1 k
  let w := periodicFrequency 1 d
  have hp : v+(1:ℝ) • w = periodicFrequency 1 (k+d) := by
    ext j
    simp [v,w,periodicFrequency,gridPoint,mul_add]
  have hm : v+(-1:ℝ) • w = periodicFrequency 1 (k-d) := by
    ext j
    simp [v,w,periodicFrequency,gridPoint,mul_add,mul_sub,sub_eq_add_neg]
  have h₁ := interpolate Q v w t 1
  have h₂ := interpolate Q v w t (-1)
  rw [hp,poly,one_pow,mul_one,mul_one] at h₁
  rw [hm,poly,mul_neg_one,neg_one_sq,mul_one,← sub_eq_add_neg] at h₂
  unfold heat centered matrixSymbol freeHeatSymbol
  simp only [neg_mul]
  rw [h₁,h₂]

theorem heat_estimate (ht : 0 ≤ t) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (k : I) (hd : squareSum (periodicFrequency 1 d) ≤ 128) :
    |heat Q k d t - main k d t| ≤ 200000*t*(Real.sqrt t+η) ∧
    |heat Q k d t| ≤ 1024*t := by
  have h := near_form ht he hu hQ (periodicFrequency 1 k) (periodicFrequency 1 d)
  have hh : t*matrixForm 1 (periodicFrequency 1 d) ≤ 128*t := by
    rw [matrixForm_one,mul_comm t]
    exact mul_le_mul_of_nonneg_right hd ht
  rw [heat_eq]
  exact ⟨h.cost ht hh,h.small_cost hh⟩

end Critical.TwoLoop.Return.Difference

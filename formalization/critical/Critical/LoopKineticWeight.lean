import Critical.LoopKineticRadial

/-! Error of the radial replacement in the contraction. The factor
of the massive frequency cancels against one Green symbol. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

variable (m : UnitTorusMollifier)

def radialWeight (m : UnitTorusMollifier) (ε τ : ℝ) (k : I) :=
  let c := radial m ε k
  2*(c^2+c)*cutoffGreenSymbol τ (massiveFrequency 1 k)^2

theorem radial_nonneg (ε τ : ℝ) (k : I) : 0 ≤ radialWeight m ε τ k := by
  have hh : 0 ≤ radial m ε k := le_max_left _ _
  simp only [radialWeight]
  positivity

theorem radial_major (ε τ : ℝ) (k : I) : radialWeight m ε τ k ≤ lattice m ε τ 1 k := by
  have hh : 0 ≤ radial m ε k := le_max_left _ _
  have hc := radial_le m ε k
  simp only [radialWeight,lattice,matrixSymbol_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ hh hc 2) hc) (by norm_num)) (sq_nonneg _)

theorem green_mass (ha : 0 < a) (τ : ℝ) : cutoffGreenSymbol τ a * a ≤ 1 := by
  rw [cutoffGreenSymbol_mul_mass ha]
  exact sub_le_self _ (Real.exp_pos _).le

theorem radial_difference (ht : 0 < τ) (ε : ℝ) (k : I) :
    |lattice m ε τ 1 k - radialWeight m ε τ k| ≤
      (48*m.radius^2*ε^2)*first m ε τ 1 k := by
  let c := covariance m ε k
  let d := radial m ε k
  let K := cutoffGreenSymbol τ (massiveFrequency 1 k)
  have hc : c ≤ 1 := (spectrum_range _ _).2
  have hd : d ≤ c := radial_le m ε k
  have hp := massiveFrequency_pos zero_lt_one k
  have hk : 0 < K := cutoffGreenSymbol_pos ht hp
  have hh : 2*(c^2+c)-2*(d^2+d) ≤ 12*loss m ε k*c := by
    have hu : c-d ≤ 2*loss m ε k*c := radial_error m ε k
    have hv := mul_le_mul_of_nonneg_right (show c+d ≤ 2 by linarith only [hc,hd])
      (sub_nonneg.mpr hd)
    linarith only [hu,hv]
  rw [abs_of_nonneg (sub_nonneg.mpr (radial_major m ε τ k))]
  simp only [lattice,radialWeight,first,matrixSymbol_one]
  rw [← sub_mul]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg K)).trans ?_
  have hi : 0 ≤ c := covariance_nn _ _ _
  calc
    _ = (48*m.radius^2*ε^2)*(c*K)*(K*massiveFrequency 1 k) := by unfold loss;ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (green_mass hp _)

end Critical.TwoLoop.Return.Kinetic

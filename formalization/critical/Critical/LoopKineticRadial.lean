import Critical.LoopKineticDerivative

/-! A radial minorant removes the angular dependence of a possibly
anisotropic mollifier. The resulting first-order error carries a
factor of the original covariance even at large frequencies. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

theorem character_price (ξ x : X) :
    1 - (spatialCharacter ξ x).re ≤ squareSum ξ * squareSum x / 2 := by
  let u := ∑ j : Fin 4, ξ j * x j
  have hh : u^2 ≤ squareSum ξ * squareSum x := Finset.sum_mul_sq_le_sq_mul_sq _ ξ x
  have he : (spatialCharacter ξ x).re = Real.cos u := by
    rw [spatialCharacter,← Complex.ofReal_sum,Complex.exp_re]
    change Real.exp (-Complex.I * (u:ℂ)).re * Real.cos (-Complex.I * (u:ℂ)).im = _
    simp [Complex.mul_re,Complex.mul_im]
  rw [he]
  linarith only [hh,Real.one_sub_sq_div_two_le_cos (x := u)]

theorem covariance_price (ξ : X) : 1 - spectrum m ξ ≤ 4*m.radius^2*squareSum ξ := by
  have h (x : X) : m.φ x - (twisted m ξ x).re ≤ m.φ x * (2*m.radius^2*squareSum ξ) := by
    by_cases hx : m.radius < ‖x‖
    · simp [twisted,m.support x hx]
    simp only [twisted,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← mul_one_sub]
    refine mul_le_mul_of_nonneg_left ((character_price ξ x).trans ?_) (m.nonneg x)
    linarith only [mul_le_mul_of_nonneg_left (square_bound m x (not_lt.mp hx)) (squareSum_nonneg ξ)]
  have he := integral_mono ((density_int m).sub (twisted_int m ξ).re)
    ((density_int m).mul_const _) h
  simp only [Pi.sub_apply] at he
  rw [integral_sub (density_int m) (twisted_int m ξ).re,integral_re (twisted_int m ξ),
    integral_mul_const,m.mass,one_mul] at he
  rw [real_spectrum]
  change 1-(transform m ξ).re ≤ _ at he
  linarith only [he,sq_nonneg (1-(transform m ξ).re)]

def loss (m : UnitTorusMollifier) (ε : ℝ) (k : I) :=
  4*m.radius^2*ε^2*massiveFrequency 1 k

def radial (m : UnitTorusMollifier) (ε : ℝ) (k : I) :=
  max 0 (1 - loss m ε k)

theorem radial_le (ε : ℝ) (k : I) : radial m ε k ≤ covariance m ε k := by
  refine max_le (covariance_nn _ _ _) (sub_le_comm.mp ?_)
  rw [covariance]
  refine (covariance_price m _).trans ?_
  rw [squareSum_smul,loss,massiveFrequency]
  exact (by nlinarith only [show 0 ≤ 4*m.radius^2*ε^2 by positivity])

theorem radial_error (ε : ℝ) (k : I) :
    covariance m ε k - radial m ε k ≤ 2*loss m ε k*covariance m ε k := by
  have hc : covariance m ε k ≤ 1 := (spectrum_range _ _).2
  have hh : 1-loss m ε k ≤ radial m ε k := le_max_right _ _
  have hn : 0 ≤ radial m ε k := le_max_left _ _
  by_cases h : 1/2 ≤ loss m ε k
  · linarith only [mul_le_mul_of_nonneg_right h (covariance_nn m ε k),hn]
  have hs : 1/2 ≤ covariance m ε k := by linarith only [h,hh,radial_le m ε k]
  have hp := massiveFrequency_pos zero_lt_one k
  have hy : 0 ≤ loss m ε k := by unfold loss;positivity
  linarith only [mul_le_mul_of_nonneg_left hs hy,hc,hh]

end Critical.TwoLoop.Return.Kinetic

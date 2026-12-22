import Critical.WardDiagonal
import Critical.WardProjection
import FixedMass.PhysicalInitialLinearNoise

/-! A majorant for the spectral exhaustion at fixed cutoff. Its
constant is allowed to depend on the cutoff. The uniform estimates
will be taken from the Gaussian moments instead. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance returnPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm.Mass

def returnCost (τ g q c d : ℝ) :=
  |g| + |c-1| + |q| *τ + |2*g*(c-1)*d| + |g*q| *τ^2

private theorem sum_bound {g q c d τ X : ℝ} {a b e : ℂ}
    (ht : 0 ≤ τ) (hx : 0 ≤ X) (ha : ‖a‖ ≤ X) (hb : ‖b‖ ≤ τ*X^2) (he : ‖e‖ ≤ τ^2*X^3) :
    ‖(g:ℂ)*a-((c-1:ℝ):ℂ)+(q:ℂ)*b-(2*g*(c-1)*d:ℝ)*a+(g*q:ℝ)*e‖ ≤
      returnCost τ g q c d * (1+X)^3 := by
  have hh : X ≤ (1+X)^3 := (by linarith only : X ≤ 1+X).trans
    (le_self_pow₀ (by linarith only [hx]) (by decide : (3:ℕ) ≠ 0))
  have hs : X^2 ≤ (1+X)^3 := by nlinarith only [hx,sq_nonneg X,pow_nonneg hx 3]
  have hc : X^3 ≤ (1+X)^3 := pow_le_pow_left₀ hx (by linarith) _
  have hp := one_le_pow₀ (by linarith only [hx] : 1 ≤ 1+X) (n := 3)
  unfold returnCost
  rw [add_mul,add_mul,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_))
    ?_)) ?_)
  all_goals simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  · exact mul_le_mul_of_nonneg_left (ha.trans hh) (abs_nonneg _)
  · exact le_mul_of_one_le_right (abs_nonneg _) hp
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hs
      ht))
      (abs_nonneg _)
  · rw [← abs_mul,← abs_mul,← abs_mul]
    exact mul_le_mul_of_nonneg_left (ha.trans hh) (abs_nonneg _)
  · rw [← abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _)))
      (abs_nonneg _)

theorem return_le (ht : 0 < τ) (g q c : ℝ) (l : I) (x : Ω) {v : UnitTorusL2}
    (hv : ‖v‖ ≤ τ*‖φ.sample W i.ε x‖) :
    ‖returnValue φ W i Q τ g q c l x v‖ ≤
      returnCost τ g q c (greenAt Q τ l) * (1+‖φ.sample W i.ε x‖)^3 := by
  have hm (u : UnitTorusL2) : ‖torusMultiplication (φ.sample W i.ε x) u‖ ≤
      ‖φ.sample W i.ε x‖ * ‖u‖ :=
    ((torusMultiplication _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (torusMultiplication_norm_le _) (norm_nonneg _))
  have he := (hm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  unfold returnValue
  apply sum_bound ht.le (norm_nonneg _)
  · unfold ξ oneMode
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one 0,one_mul]
    simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] using
      hm (torusOperatorMode 1 0)
  · unfold return₂
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one l,one_mul]
    exact he.trans_eq (by ring)
  · unfold return₃
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul hv he (norm_nonneg _)
      (by positivity)).trans_eq (by ring))

end Critical.Trajectory.FirstContact.Outer

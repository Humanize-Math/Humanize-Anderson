import PaperAlignment.CommonPhiInitialScalar

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


theorem local_budget {X R C D J n P M E Q : ℝ} (ht : 0 < t)
    (hD : 0 < D) (hr : 0 ≤ R) (hJ : 0 ≤ J) (hn : 0 ≤ n) (hP : 0 ≤ P)
    (hM : 0 ≤ M) (he : 0 ≤ E) (hd : D ≤ R*t)
    (hj : C ≤ J*n) (hx : |X| ≤ C*(M/t*E))
    (hf : (R+4*P*R^2)*J*M*n*E ≤ Q) :
    D*|X| ≤ Q ∧ D^2*(4*(P/t))*X ≤ Q := by
  have hh := hx.trans (mul_le_mul_of_nonneg_right hj (by positivity))
  constructor
  · refine (mul_le_mul hd hh (abs_nonneg _) (by positivity)).trans ?_
    have heq : R*t*(J*n*(M/t*E)) = R*J*M*n*E := by field_simp; ring
    rw [heq]
    refine le_trans ?_ hf
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hJ) hM) hn) he
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hD.le hd 2) (by positivity : 0 ≤ 4*(P/t))) hh
    (abs_nonneg _) (by positivity)).trans ?_
  have heq : (R*t)^2*(4*(P/t))*(J*n*(M/t*E)) = 4*P*R^2*J*M*n*E := by field_simp; ring
  rw [heq]
  refine le_trans ?_ hf
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hr) hJ) hM) hn) he

theorem initial_square {Q C D ε X : ℝ} (he : 0 < ε) (hq : 0 ≤ Q) (hq' : Q ≤ 1)
    (hm : |c| ≤ C*Q*(ε⁻¹)^2) (hx : X ≤ Q*(D/ε^2)^2+c^2) :
    (ε^2)^2*X ≤ (D^2+C^2)*Q := by
  have hh : ε^2*|c| ≤ C*Q := by
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
    rw [mul_left_comm,inv_pow,mul_inv_cancel₀ (sq_pos_of_pos he).ne',mul_one]
  have hc : (ε^2)^2*c^2 ≤ C^2*Q := by
    have hu := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hh 2
    rw [mul_pow,mul_pow,sq_abs] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (show Q^2 ≤ Q by rw [sq]; exact mul_le_of_le_one_right hq hq')
      (sq_nonneg _))
  have hd : (ε^2)^2*(Q*(D/ε^2)^2) = D^2*Q := by
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (ε^2)),hd,hc]

end Micro
end PhiPlane
end Critical.Shield.Prescribed

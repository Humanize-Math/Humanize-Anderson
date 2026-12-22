import Critical.NodeTariff
import Critical.NodeUniform
import Critical.MaskedCost

/-! Polynomial scale losses at the two positive nodes. The
normalization d⁴ is retained explicitly. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {n g h δ D H d W : ℝ} {a : ℕ}

private theorem budget_le (hn : 1 ≤ n) (hd : 0 ≤ D) (_hh : 0 < h)
    (hg : 0 < g) (hs : g⁻¹ ≤ n) (hw : h⁻¹ ≤ n^a) :
    LocalAverage.budget D h n g (n^24) ≤
      (4*(2*(2*D+1))+2*(4*(4*Real.pi*Real.exp 5)))*n^(a+50) := by
  have hn' := zero_lt_one.trans_le hn
  unfold LocalAverage.budget
  rw [div_eq_mul_inv,add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)) ?_
  refine le_trans (b := n^a*(2*((n^24)^2*(4*(4*Real.pi*Real.exp 5*n*n))))) ?_ ?_
  · gcongr
  · rw [pow_add]
    exact le_of_eq (by ring)


def multiplier (D δ : ℝ) :=
  let Q := 4*(2*(2*δ⁻¹+1))+2*(4*(4*Real.pi*Real.exp 5))
  4*factorAt (loss D+3) (Real.sqrt (1+2*loss D))*(1+2*Q)

theorem multiplier_nonneg (hd : 0 < δ) (hD : 0 ≤ D) : 0 ≤ multiplier D δ := by
  unfold multiplier
  dsimp only
  unfold factorAt loss
  positivity

theorem node_fee (hd : 0 < δ) (hD : 0 ≤ D) (hw : 0 < W) (hH : 1 ≤ H)
    (hr : Rate a n δ h g) :
    2*tariff (loss D+3) (Real.sqrt (1+2*loss D)) H (W^2/2) d*
      (1^3+2*allowance δ h n g) ≤
        multiplier D δ*n^(a+50)*H^3*(W^2)⁻¹*d^4 := by
  let Q := 4*(2*(2*δ⁻¹+1))+2*(4*(4*Real.pi*Real.exp 5))
  let J := factorAt (loss D+3) (Real.sqrt (1+2*loss D))
  have hJ : 0 ≤ J := by unfold J factorAt loss; positivity
  have hn := hr.large
  have hn' := zero_lt_one.trans_le hn
  have h₀ : 0 ≤ H := zero_le_one.trans hH
  have hh : 1^3+2*allowance δ h n g ≤ (1+2*Q)*n^(a+50) := by
    have hu : allowance δ h n g ≤ Q*n^(a+50) :=
      budget_le hn (inv_nonneg.mpr hd.le) hr.pos hr.first hr.scale hr.price
    linarith only [hu,show (1:ℝ) ≤ n^(a+50) from one_le_pow₀ hn]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num)
    (tariff_pos (half_pos (sq_pos_of_pos hw)) (by unfold loss; positivity) _ _ _))).trans ?_
  unfold tariff
  change 2*(J*H^2*d^4/(W^2/2))*((1+2*Q)*n^(a+50)) ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by decide : 2 ≤ 3))
      (mul_nonneg (multiplier_nonneg hd hD) (by positivity))) (by positivity)) (by positivity))
  change _ ≤ 4*J*(1+2*Q)*n^(a+50)*H^2*(W^2)⁻¹*d^4
  apply le_of_eq
  field_simp
  ring

end Critical.Collar.Node

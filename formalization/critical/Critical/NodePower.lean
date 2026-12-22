import Critical.NodeBudget

/-! Four powers of N pay for the enlargement of each covered cell.
The same U is used for all masks on the mesh. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {n N R₀ : ℝ}

def overlap (R N : ℝ) := (2*(R*N)+1)^4

theorem overlap_pos (hr : 0 < R₀) (hN : 0 < N) : 0 < overlap R₀ N := by
  unfold overlap
  positivity

theorem pay_overlap (hr : 0 < R₀) (hN : 0 < N) {B : ℝ} (hb : 704 ≤ B) :
    704*(overlap R₀ N)⁻¹*overlap R₀ N ≤ B := by
  rw [mul_assoc,inv_mul_cancel₀ (overlap_pos hr hN).ne',mul_one]
  exact hb

theorem polynomial {M u : ℝ} (hr : 0 < R₀) (hM : 0 ≤ M) (hu : 63 ≤ u) :
    ∀ᶠ N in atTop, ∀ n : ℝ, 0 ≤ n → n ≤ 2*N →
      M*n^58 ≤ (overlap R₀ N)⁻¹*N^u := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2*R₀+1)^4*M*2^58)] with N hN hn n ha hb
  have hp := zero_lt_one.trans_le hN
  rw [le_inv_mul_iff₀ (overlap_pos hr hp)]
  have he : overlap R₀ N ≤ ((2*R₀+1)*N)^4 := by
    unfold overlap
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hN]) 4
  have hu' : N^63 ≤ N^u := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num; exact hu)
  refine (mul_le_mul he (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha hb 58) hM) (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ hu'
  rw [mul_pow,mul_pow]
  convert mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ N^62) using 1 <;> ring

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {b : Activation r}
  {i : ℕ} (a : ActiveRadius s.β (scale i)) (W : Operator) {δ D g h H : ℝ}

theorem absorb (hr : Rate 8 n δ h g) (hd : 0 < δ) (hD : 0 ≤ D)
    (hH : H = 1+‖W‖*((s.z i)^2)⁻¹)
    (hp : multiplier D δ*n^58 ≤ (overlap R₀ (scale i))⁻¹*(scale i)^b.p) :
    2*tariff (loss D+3) (Real.sqrt (1+2*loss D)) H (a.w^2/2) (s.d i)*
      (1^3+2*allowance δ h n g) ≤ siteFactor b i a W (overlap R₀ (scale i))⁻¹ := by
  have hh : 1 ≤ H := (le_add_of_nonneg_right (by positivity)).trans hH.ge
  refine (node_fee (d := s.d i) hd hD a.radius.1 hh hr).trans ?_
  rw [hH,siteFactor,div_pow,inv_div]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hp (by positivity : 0 ≤ (1+‖W‖*((s.z i)^2)⁻¹)^3))
    (by positivity : 0 ≤ (a.w^2)⁻¹)) (by positivity : 0 ≤ (s.d i)^4)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

end Critical.Collar.Node

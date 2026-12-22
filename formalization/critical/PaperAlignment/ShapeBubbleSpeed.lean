import PaperAlignment.ShapeBubbleOrigin
import PaperAlignment.ShapeBubbleClock

/-! A pointwise bound on the derivative of y+C with a physical lattice
input, uniform before the choice of direction, piece and reference.
E controls only the local kinetic and coupling velocity errors. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}


theorem scaled_error {v p u r E B : ℝ} (hv : |v + p^2*u| ≤ p^2 * E)
    (hu : |u-r| ≤ B) : |v + p^2*r| ≤ p^2 * (E+B) := by
  rw [show v + p^2*r = (v + p^2*u) - p^2*(u-r) by ring,mul_add]
  refine (abs_sub _ _).trans (add_le_add hv ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

theorem speed_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ L ≥ ℓ^2, ∀ Q : Entries,
      matrixCube (Matrix.of Q) (1/ℓ^3) → ∀ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1,
      ∀ (G H : KineticMatrix) (q v E : ℝ),
      matrixCube G (1/ℓ^3) → 0 < q →
      (∀ i j, |H i j + q * angular m n ht Q i j| ≤ q * E) →
      |v + q^2 * gridSpeed m n L ℓ (Matrix.of Q) t| ≤ q^2 * E →
      |speed G H q v - finiteSpeed m n origin t / d₀| ≤ C/ℓ^2 + 10*E/d₀ := by
  obtain ⟨K,hK,hk⟩ := grid_origin_error m n
  obtain ⟨D,hD,hd⟩ := finite_origin_size m n
  have hp := d₀_range.1
  refine ⟨(1024 + 2*K + 9*D)/d₀,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop (4:ℝ)] with ℓ hh hℓ L hL Q hQ t ht G H q v E hG hq hH hv
  obtain ⟨hi,hb⟩ := hh L hL Q hQ
  have ha : 1/ℓ^3 ≤ (1/32:ℝ) :=
    one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (32:ℝ) ≤ 4^3) (pow_le_pow_left₀ (by norm_num) hℓ 3))
  have hs := det_control (by positivity) ha hG
  have hc := trace_speed m n ht hi (fun i j => (hG i j).trans ha)
    (near_tensor hQ hG) hq hH
  refine (scalar_error hq hc (scaled_error hv (hb t ht)) hs (by linarith only [abs_le.mp hs,ha])
    (hd t ht)).trans ?_
  have h₁ : 1/ℓ^3 ≤ 1/ℓ^2 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith : 1 ≤ ℓ) (by decide))
  rw [div_right_comm (1024 + 2*K + 9*D),← add_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [← mul_one_div (1024+2*K+9*D),← mul_one_div K]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₁ hD.le]

end Critical.TwoLoop.Return.FinitePart.Mixing
end

import Critical.LoopDeviation
import Critical.LoopWindow

/-! Payment of the trace remainder on the microscopic window.
The extra upper bound ℓ⁴ ≤ N^(1/8) allows the manuscript scale. -/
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
variable (m : UnitTorusMollifier) {C N δ : ℝ}

theorem time_small (hn : 1 ≤ N) (hl : N ≤ L) (hu : T ≤ N) :
    Real.sqrt (L⁻¹^2*T) ≤ 1/Real.sqrt N ∧ L⁻¹^2*T ≤ 1/Real.sqrt N := by
  have hp := zero_lt_one.trans_le hn
  have hL := hp.trans_le hl
  have hz : L⁻¹^2*T ≤ 1/N := by
    rw [inv_pow,inv_mul_le_iff₀ (by positivity),← mul_div_assoc,mul_one,le_div_iff₀ hp]
    exact mul_le_mul (hu.trans hl) hl hp.le hL.le |>.trans_eq (sq L).symm
  have hs := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one] at hs
  exact ⟨hs,hz.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hn]⟩))⟩

theorem power_small (hn : 1 ≤ N) (hd : δ ≤ 1/100) (hs : T^2 ≤ N^(1/8:ℝ)) :
    T^2*(1/Real.sqrt N) ≤ N^(-δ) := by
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ N^(1/8:ℝ)*(1/Real.sqrt N) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = N^((1/8:ℝ)-1/2) := by rw [Real.sqrt_eq_rpow,Real.rpow_sub hp];ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])

theorem error_small (hn : 1 ≤ N) (hl : N ≤ L) (hu : T ≤ N)
    (hd : δ ≤ 1/100) (hs : T^2 ≤ N^(1/8:ℝ)) (hc : 0 ≤ C) :
    error C T (L⁻¹^2*T) (2/Real.sqrt N) ≤ 3000000*C*N^(-δ) := by
  obtain ⟨h₁,h₂⟩ := time_small hn hl hu
  have he : 800000*(Real.sqrt (L⁻¹^2*T)+2/Real.sqrt N)+256*(L⁻¹^2*T) ≤
      3000000*(1/Real.sqrt N) := by
    rw [show 2/Real.sqrt N = 2*(1/Real.sqrt N) by ring]
    linarith only [h₁,h₂,show 0 ≤ 1/Real.sqrt N by positivity]
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ C*T^2 by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (power_small hn hd hs) hc]

end Critical.TwoLoop.Return.Difference

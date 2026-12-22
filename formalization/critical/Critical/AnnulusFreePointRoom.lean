import Critical.AnnulusFreeShortage
import Critical.AnnulusFreeAllowance
import Critical.AnnulusPointRoute


noncomputable section
namespace Critical.Tangent.FreeSum
open Real Filter Topology
set_option maxHeartbeats 420000


open Critical.Shield.Method.Vary.Gauge.Board
variable {N M θ D H e : ℝ}

theorem point_room (hq : Shortage N θ M) (hQ : 4096 ≤ allowance N θ)
    (hd : 0 ≤ D) (hh : 0 ≤ H) :
    2*(cellPrice N M * D + N^(-1/7:ℝ)*H) ≤ allowance N θ*(D+reserve N H/2)/8 := by
  have hn := zero_lt_one.trans_le hq.large
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have h₁ : 16*cellPrice N M ≤ allowance N θ := by
    nlinarith only [hQ,hq.square,hq.budget,sq_nonneg (localCap N θ-2),
      mul_nonneg Turn.stop_nonneg hc]
  have h₂ : N^(-1/7:ℝ)*H ≤ 8*reserve N H := by
    have hw : N^(-1/7:ℝ) ≤ N^(1/5000:ℝ)*N^(-1/8:ℝ) := by
      rw [←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num)
    exact (mul_le_mul_of_nonneg_right hw hh).trans_eq (by unfold reserve; ring)
  have hc' : 0 ≤ reserve N H := by unfold reserve; positivity
  linarith only [mul_le_mul_of_nonneg_right h₁ hd,h₂,mul_le_mul_of_nonneg_right hQ hc',hc']

theorem point_receiver (hn : 64 ≤ N) (hh : 0 ≤ H) (ht : θ ≤ 1/100000000)
    (hq : 4096 ≤ allowance N θ) (he : 0 ≤ e)
    (hu : e ≤ 8*N^(1/1000:ℝ)) :
    3*(N^(-1/7:ℝ)*H) ≤ ((reserve N H/2)/(2+4*e))/2/8 := by
  have hn' : 0 < N := by linarith
  have h := receiver_price hn hh ht hq he hu
  change _ ≤ (reserve N H/2)/(2+4*e)/8 at h
  linarith only [h,show 0 ≤ N^(-1/7:ℝ)*H by positivity]

end Critical.Tangent.FreeSum

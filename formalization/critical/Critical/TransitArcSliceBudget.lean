import Critical.TransitArcMassTrack
import Critical.TransitArcMassDecay

noncomputable section
namespace Critical.Shield.Method.Vary.Batch
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open Gauge Gauge.Shot LinearFlow Tangent
set_option maxHeartbeats 480000
variable {β γ κ N M t d C D L : ℝ}

def sliceCost (κ N : ℝ) := 2*Real.exp (-(700*(κ*N)))

theorem slice_price (hk : 0 < κ) :
    ∀ᶠ N in atTop, Meter.AbsoluteCost N ((4*N)^108) (sliceCost κ N) (modePrice κ N/3) := by
  filter_upwards [Reset.eventually_poly (show 0 < 203*κ by positivity) 109 (3*(8+4^108)),
    Reset.eventually_poly (show 0 < κ from hk) 0 24,eventually_ge_atTop (1:ℝ)]
    with N hC he h₁
  have hn := zero_lt_one.trans_le h₁
  have hc : 3*(8+(4*N)^108)*N ≤ Real.exp (203*κ*N) := by
    apply le_trans _ hC
    rw [mul_pow,show (109:ℕ) = 108+1 by decide,pow_succ N 108,← mul_assoc _ (N^108) N]
    apply mul_le_mul_of_nonneg_right _ hn.le
    rw [mul_assoc,add_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h₁)) le_rfl
  rw [pow_zero,mul_one] at he
  have hd : 606*κ*N ≤ 700*(κ*N) := by linarith only [mul_pos hk hn]
  unfold sliceCost modePrice
  refine ⟨hn,?_,Real.exp (202*κ*N),Real.exp_pos _,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    have hi := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(700*(κ*N)))).le
    rw [← Real.exp_add] at hi
    have hu := Real.exp_le_exp.mpr
      (show κ*N + -(700*(κ*N)) ≤ -(201*κ)*N by linarith only [hd,mul_pos hk hn])
    linarith only [hi,hu]
  have ht : Real.exp (202*κ*N)^3 * Real.exp (-(700*(κ*N))) ≤ 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [hd]
  rw [show Real.exp (202*κ*N)^2*(Real.exp (-(201*κ)*N)/3) =
      Real.exp (203*κ*N)/3 by
    rw [← mul_div_assoc,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    rw [show 2*(202*κ*N) + -(201*κ)*N = 203*κ*N by ring] ]
  refine (mul_le_mul_of_nonneg_left (show 2*Real.exp (202*κ*N)^3*
    (2*Real.exp (-(700*(κ*N)))+2*Real.exp (-(700*(κ*N))))+(4*N)^108 ≤ 8+(4*N)^108 by
      linarith only [ht]) hn.le).trans ?_
  linarith only [hc]


theorem slice_budget (hp : 0 < β) (hb : 40*β ≤ κ) (hk : 0 < κ)
    (hg : 400000*κ ≤ γ) (hu : γ ≤ 1/1000) :
    ∀ᶠ N in atTop, ∀ {M d : ℝ}, M ∈ Icc (N/2) (4*N) → 0 ≤ d →
      |d| ≤ Real.exp (5*β*M) →
      StepFee (β/2) M (-γ*N) (γ/2) d (sliceCost κ N) := by
  filter_upwards [mass_column_decay (half_pos hp) hk hg hu,
    Reset.eventually_poly hk 0 (9+columnCeiling (β/2)),eventually_gt_atTop (0:ℝ)]
    with N he hc hn M d hm hd hd'
  rw [pow_zero,mul_one] at hc
  rw [abs_of_nonneg hd] at hd'
  have ht := mul_pos hk hn
  have hh : d ≤ Real.exp (κ*N) := hd'.trans (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hm.2 hp.le,mul_le_mul_of_nonneg_right hb hn.le,ht]))
  have hγ : 0 < γ := by linarith only [hg,hk]
  have hD : Real.exp (-((γ/2)*M)/60) ≤ Real.exp (-(1600*(κ*N))) := by
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hg hn.le,mul_le_mul_of_nonneg_left hm.1 hγ.le,ht]
  have hL := he hm
  rw [show -(1000*κ)*N = -(1000*(κ*N)) by ring] at hL
  exact mass_steps ht hd hh (sq_nonneg _) hc (Real.exp_pos _).le hD hL

end Critical.Shield.Method.Vary.Batch

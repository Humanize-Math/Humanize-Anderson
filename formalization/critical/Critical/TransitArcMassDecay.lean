import Critical.TransitArcWaveAverage
import Critical.TransitArcSwitchPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open Gauge Gauge.Shot Gauge.Strip LinearFlow Tangent
set_option maxHeartbeats 480000
variable {β γ κ N M t d C D L : ℝ}

theorem mass_column_decay (hp : 0 < β) (hk : 0 < κ)
    (hg : 400000*κ ≤ γ) (hu : γ ≤ 1/1000) :
    ∀ᶠ N in atTop, ∀ {M : ℝ}, M ∈ Icc (N/2) (4*N) →
      columnError β M (-γ*N) ≤ Real.exp (-(1000*κ)*N) := by
  have hw := waveCost_pos hp
  have hs := slotConst_pos (half_pos hp)
  have hc : 0 ≤ columnCeiling β := sq_nonneg _
  filter_upwards [Reset.eventually_poly hk 6 (waveCost β*4^6),
    Reset.eventually_poly hk 30 (2*slotConst (β/2)*4^30),
    Reset.eventually_poly hk 0 (4*columnCeiling β),Reset.eventually_poly hk 0 3,
    eventually_gt_atTop (0:ℝ)] with N h₁ h₂ h₃ h₄ hn M hm
  have hm' : 0 < M := (half_pos hn).trans_le hm.1
  rw [pow_zero,mul_one] at h₃ h₄
  have ha : waveCost β*M^6 ≤ Real.exp (κ*N) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm'.le hm.2 _) hw.le) ?_
    rwa [mul_pow,← mul_assoc]
  have hb : 2*slotConst (β/2)*M^30 ≤ Real.exp (κ*N) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm'.le hm.2 _)
      (by positivity)) ?_
    rwa [mul_pow,← mul_assoc]
  have hg' := mul_le_mul_of_nonneg_right hg hn.le
  have ht := mul_le_mul_of_nonneg_right hu hn.le
  have h₀ : radiusTime (-γ*N) ≤ Real.exp (-γ*N) := by
    rw [radiusTime,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [hg',mul_pos hk hn]
  have h₀' : Real.exp (-(64*M)) ≤ Real.exp (-γ*N) :=
    Real.exp_le_exp.mpr (by linarith only [ht,hm.1,hn])
  unfold columnError
  rw [mul_right_comm 4]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
    (mul_le_mul hb h₀ (Mass.pos _).le (Real.exp_pos _).le))
    (mul_le_mul h₃ h₀' (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  rw [← two_mul,← add_one_mul,show (2:ℝ)+1=3 by norm_num]
  refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hg',mul_pos hk hn]

theorem mass_steps (ht : 0 < t) (hd : 0 ≤ d) (hd' : d ≤ Real.exp t)
    (hc : 0 ≤ C) (hc' : 9+C ≤ Real.exp t)
    (hD : 0 ≤ D) (hD' : D ≤ Real.exp (-(1600*t))) (hL : L ≤ Real.exp (-(1000*t))) :
    ∃ n : ℕ, 0 < n ∧ 3*(n:ℝ)*D + 3*d*L + d/(n:ℝ)*C ≤ 2*Real.exp (-(700*t)) := by
  let n := ⌈Real.exp (800*t)⌉₊
  have hn : Real.exp (800*t) ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : 0 < (n:ℝ) := (Real.exp_pos _).trans_le hn
  have hu : (n:ℝ) ≤ 2*Real.exp (800*t) := by
    have hh : (n:ℝ) < Real.exp (800*t) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith only [hh,Real.one_le_exp (show 0 ≤ 800*t by positivity)]
  have ha : (n:ℝ)*D ≤ 2*Real.exp (-(799*t)) := by
    refine (mul_le_mul hu hD' hD (by positivity)).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hb : d*L ≤ Real.exp (-(799*t)) := by
    refine (mul_le_mul_of_nonneg_left hL hd).trans
      ((mul_le_mul_of_nonneg_right hd' (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have he : d/(n:ℝ) ≤ Real.exp (-(799*t)) := by
    rw [div_le_iff₀ hn']
    refine hd'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le))
    rw [← Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by ring)
  refine ⟨n,by exact_mod_cast hn',?_⟩
  have hi := mul_le_mul_of_nonneg_right hc' (Real.exp_pos (-(799*t))).le
  rw [← Real.exp_add] at hi
  have hh : Real.exp (t+ -(799*t)) ≤ Real.exp (-(700*t)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith only [ha,hb,mul_le_mul_of_nonneg_right he hc,hi,hh,Real.exp_pos (-(700*t))]

end Critical.Shield.Method.Vary

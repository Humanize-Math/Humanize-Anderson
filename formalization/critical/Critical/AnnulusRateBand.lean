import Critical.AnnulusRateWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRateBandInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)

variable (z : ℕ → Ω) (V : ℕ → Op) {g U : ℝ}


variable {D' k n d : ℕ} {u : ℝ}

theorem fast_time {r : ℝ} (h₁ : 1+q.setup.g ≤ r) {i l : ℕ}
    (hi : i ≤ l) (hl : l ≤ s.grid.k) :
    s.grid.t l ≤ r^(l-i)*s.grid.t i := by
  induction hi with
  | refl => simp
  | @step l h ih =>
    rw [Nat.succ_sub h,pow_succ',mul_assoc]
    have hr := add_nonneg zero_le_one q.setup.ratio.le
    exact (s.grid.step l hl).2.trans
      (mul_le_mul h₁ (ih (Nat.le_of_succ_le hl)) (s.grid.pos _).le (hr.trans h₁))

theorem time_discount {l : ℕ} (hj : j < s.grid.k) (hl : l < j)
    (hu : 1+q.setup.g ≤ u^D') (hu' : 1 ≤ u)
    (ht : A^(d*D') * s.grid.t (l+1) < τ) :
    A^d * u^l ≤ u^j := by
  have he := ht.trans_le (fast_time (s:=s) hu (Nat.succ_le_succ hl.le) hj)
  have he' := lt_of_mul_lt_mul_right he (s.grid.pos _).le
  rw [Nat.succ_sub_succ_eq_sub,pow_mul,← pow_mul u,Nat.mul_comm D',pow_mul] at he'
  have ha := lt_of_pow_lt_pow_left₀ D' (pow_nonneg (zero_le_one.trans hu') _) he'
  refine (mul_le_mul_of_nonneg_right ha.le (pow_nonneg (zero_le_one.trans hu') _)).trans_eq ?_
  rw [← pow_add,Nat.sub_add_cancel hl.le]

theorem stationary_band (hk : k ≤ s.grid.k) (hz : h.Follows z 0 V 0 k)
    (hg : ‖V 0‖ ≤ g) (hp : RateProbes s K)
    (hs : Cloud.CompactPast s.grid (fun l => h.mask l z) k n ((2*(n+1))*D') A)
    (ha : ((n:ℝ)+1)*activationReach m A ≤ A^2+1)
    (h₁ : 1+stageGain s K ≤ A^2) (h₂ : cellGain m K+stageGain s K ≤ A^2)
    (hu : 1+q.setup.g ≤ u^D') (hu' : 1 ≤ u) :
    ∀ j < k, ∀ x, h.amplitudeNorm z V j x ≤ A^(2*(n+1))*u^j*g := by
  have hn := (norm_nonneg _).trans hg
  have h₀ := zero_le_one.trans hu'
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj x
    have hu₀ := one_le_pow₀ (n := j) hu'
    have hw := (h.stationary_window z V (hj.trans_le hk) hj.le hz hg hp hs ha
      (mul_nonneg (zero_le_one.trans hu₀) hn) x (by
        intro l hl ht u'
        exact (ih l hl (hl.trans hj) u').trans (mul_le_mul_of_nonneg_right
          (time_discount (hj.trans_le hk) hl hu hu' ht) hn)))
    refine hw.trans ?_
    have he : cellGain m K*g + stageGain s K*(u^j*g) ≤ A^2*(u^j*g) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂
        (mul_nonneg (zero_le_one.trans hu₀) hn))
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn hu₀)
        (cellGain_nonneg _ _)) le_rfl
    have hl := stageGain_nn s K
    have hc := cellGain_nonneg m K
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n) he
      (by positivity) (pow_nonneg (sq_nonneg _) _)).trans_eq ?_
    rw [pow_mul,pow_succ]
    ring

end Room
end Gauge
end Critical.Shield.Method.Vary

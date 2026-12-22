import Critical.SpatialRestartTiltCash

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
variable {b c a₀ a₁ m n : ℕ}

theorem log_upper (hn : Wide N) : 60*Real.log (H) ≤ H := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw := Real.log_le_sub_one_of_pos (show 0 < H/120 by positivity)
  rw [Real.log_div hh.ne' (by norm_num)] at hw
  linarith only [hw,Real.log_le_sub_one_of_pos (show (0:ℝ) < 120 by norm_num),hn.2.1]

def start (N r u : ℝ) := max r (u-60*Real.log (Origin.root N))

theorem start_le (hn : Wide N) (hr : r ≤ u) :
    r ≤ start N r u ∧ start N r u ≤ u ∧ u - start N r u ≤ H := by
  unfold start
  exact ⟨le_max_left _ _,max_le hr (by linarith only [log_lower hn]),
    by linarith only [log_upper hn,le_max_right r (u-60*Real.log (H))]⟩

theorem discount (hn : Wide N) (ht : t ≤ u - n*Real.log (H)) :
    Real.exp (t-u) ≤ 1/(H)^n := by
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [← Real.exp_log hh] at ht ⊢
  rw [Real.log_exp] at ht
  rw [one_div,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
  linarith only [ht]

theorem start_fee {z : ℂ} (hn : Wide N) (hd : 0 ≤ d)
    (ht : t = start N r u) (hu : t ≤ u)
    (h₁ : 1 ≤ n) (h₂ : a₀ ≤ b+120) (h₃ : a₁ ≤ b+n) (h₄ : a₁+n ≤ c)
    (hc : t=r → shade (radiusTime t) k * ‖z‖ ≤ d*(1/(H)^c))
    (hf : shade (radiusTime t) k * ‖z‖ ≤ d*(1/(H)^b)*(radiusTime t*frequency k)) :
    shade (radiusTime u) k * ‖z‖ ≤ (32*d)*cash N r u a₀ a₁ := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hv := log_lower hn
  have he : 1/(H)^a₁*Real.exp (r-u) ≤ cash N r u a₀ a₁ :=
    le_add_of_nonneg_left (by positivity)
  rcases le_total r (u-60*Real.log (H)) with hl|hl
  · rw [start,max_eq_right hl] at ht
    have hg : Real.exp (2*(t-u)) ≤ 1/(H)^120 :=
      remote (n:=60) hn (by norm_num;exact ht.le)
    refine (dampen (by linarith only [ht,hv] : t ≤ u-1) (by positivity) hf).trans
      ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (paid hn h₂) (by positivity))
    rw [pow_add]
    field_simp
  rw [start,max_eq_left hl] at ht
  subst t
  rcases le_total r (u-n*Real.log (H)) with hl|hl
  · have hl' : 1 ≤ (n:ℝ)*Real.log (H) := one_le_mul_of_one_le_of_one_le (by exact_mod_cast h₁) hv
    have hg := mul_le_mul_of_nonneg_right (discount hn hl) (Real.exp_pos (r-u)).le
    rw [← Real.exp_add,← two_mul] at hg
    refine (dampen (by linarith only [hl,hl'] : r ≤ u-1) (by positivity) hf).trans
      ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (cheaper hn h₃) (Real.exp_pos _).le).trans he) (by positivity))
    rw [pow_add]
    field_simp
  have hg := recent (r:=r) hn hl
  rw [sub_self,Real.exp_zero] at hg
  have hl' : 1/(H)^c ≤ 1/(H)^a₁*Real.exp (r-u) := by
    refine (cheaper hn h₄).trans ?_
    rw [pow_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      ((div_le_iff₀' (by positivity : 0 < (H)^n)).mpr hg) (by positivity))
    field_simp
  refine (mul_le_mul_of_nonneg_right (shade_mono k hu) (norm_nonneg _)).trans
    ((hc rfl).trans ?_)
  exact mul_le_mul (by linarith only [hd]) (hl'.trans he) (by positivity) (by positivity)
end Tilt
end Critical.Tangent.Cubic.Feed.Scalar


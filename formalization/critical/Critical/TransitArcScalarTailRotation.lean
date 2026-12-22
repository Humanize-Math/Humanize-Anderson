import Critical.TransitArcScalarTailSlope

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


variable {T A C U z : ℝ}

theorem template_tail (hn : 0 < N) (hk : 0 ≤ K) (hb : |b| ≤ K/N)
    (hs : 0 < s) (hl : ‖L‖ ≤ 1) (r T t v : ℝ) (k : I) :
    |templateMark b v s L k| ≤
      ((12*K+64*K^2)/N*tailWeight N r T t v)*weight s k := by
  have hw : s ≤ weight s k := warm_small hs.le k
  let D := tailWeight N r T t v
  have hh : 1/N+|v| ≤ D := tail_persistent hn r T t v
  have h₀ : 1/N ≤ D := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  have h₁ : |v| ≤ D := (le_add_of_nonneg_left (by positivity)).trans hh
  have hd : 0 ≤ D := (tail_positive hn r T t v).le
  have h₂ : |b| * |b| ≤ (K/N)*(K*D) :=
    mul_le_mul hb (hb.trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left h₀ hk))) (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul hb h₁ (abs_nonneg _) (by positivity)
  unfold templateMark
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2),sq b]
  rw [mul_assoc (2:ℝ) |b|]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₃ zero_le_two)
    (kernel_bound hs k) (abs_nonneg _) (by positivity))
      (mul_le_mul h₂ (insertion_bound hs hl k) (abs_nonneg _) (by positivity))).trans ?_
  exact le_trans (le_of_eq (by unfold D;ring))
    (mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (12*K+64*K^2)/N*D by positivity))

theorem middle_error (hn : Wide N) (hz : Real.exp (z-t) ≤ 1/N)
    (r T v : ℝ) :
    4*cornerCost N z t 111 ≤ 1/N*tailWeight N r T t v := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : 1/(H)^100 = 1/N := by rw [hundred hp]
  have h₀ : 8*(1/(H)^111) ≤ 1/N := by
    refine le_trans (b:=(H)*(1/(H)^111))
      (mul_le_mul_of_nonneg_right (by linarith only [hn.2.1]) (by positivity)) ?_
    exact le_trans (le_of_eq (by field_simp;ring)) ((cheaper hn (by decide : 100 ≤ 110)).trans_eq hw)
  have hv : 1/N ≤ tailWeight N r T t v :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (tail_persistent hp r T t v)
  unfold cornerCost
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1/(H)^111 by positivity),
    mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 1/N by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1/N by positivity)]

def tailFactor (K : ℝ) := 256*Stay.traceMass*(12*K+64*K^2+1)

theorem Tracked.rotation (hn : Wide N) (hs : 0 < σ) (hk : 0 ≤ K)
    (hb : |base μ V| ≤ K/N) (hl : ‖L‖ ≤ 1) (hz : Real.exp (z-t) ≤ 1/N)
    (h : Tracked μ V N σ z t L) (a : RealAxis.HeatSymbol) (r T : ℝ) :
    ‖rotation a t (variation μ V) 0 0‖ ≤
      σ*(tailFactor K/N*tailWeight N r T t (mark μ V σ)) := by
  have hp := zero_lt_one.trans_le hn.1
  let D := tailWeight N r T t (mark μ V σ)
  have hd : 0 < D := tail_positive hp _ _ _ _
  let M := (12*K+64*K^2+1)/N*D
  have hm : 0 < M := by unfold M;positivity
  refine le_trans (rotation_price (F:=variation μ V) (mul_nonneg hs.le hm.le) ?_ a) ?_
  · intro k
    let B := (σ:ℂ)*templateMark (base μ V) (mark μ V σ) (radiusTime t) L k
    have ho := norm_add_le (variation μ V 0 0 k - B) B
    rw [sub_add_cancel] at ho
    refine ho.trans ?_
    have hv := (h k).2
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (middle_error hn hz r T (mark μ V σ)) (weight_pos (pos t) k).le) hs.le
    have he := template_tail hp hk hb (pos t) hl r T t (mark μ V σ) k
    have h₀ : ‖B‖ ≤ σ*(((12*K+64*K^2)/N*D)*weight (radiusTime t) k) := by
      unfold B
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
        Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left he hs.le
    refine (add_le_add (hv.trans hu) h₀).trans_eq ?_
    unfold M D
    ring
  unfold M D tailFactor
  exact le_of_eq (by ring)

end Critical.Tangent.Cubic.Feed.Scalar

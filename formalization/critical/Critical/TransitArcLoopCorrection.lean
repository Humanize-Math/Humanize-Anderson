import Critical.TransitArcLoopWheel
import Critical.TransitArcLoopProduct
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


variable {k l : I} {d b : ℂ} {N σ r : ℝ}
local notation "H" => Origin.root N
local notation "s" => radiusTime t


theorem Wide.triple_price (hn : Wide N) :
    128*Stay.traceMass*(2*(allowanceScale N * (1/Real.sqrt N)^3)) ≤ 1/(H)^148 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hp := zero_lt_one.trans_le hn.1
  have he : Real.sqrt N = (H)^50 := by
    rw [Real.sqrt_eq_rpow]
    unfold Origin.root
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hx := hn.external.2
  rw [he] at hx ⊢
  refine le_trans (le_of_eq ?_) ((mul_le_mul hn.2.2
    (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 1/(H)^50))
    (by have hu : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
        positivity) hh.le).trans_eq ?_)
  · ring
  field_simp
  ring

def cubicTilt (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ)
    (V : Channels Ω) (d : ℂ) (l : I) := 2 * factor a t * d * rotation a t (triangle μ V) 0 l

theorem cubic_tilt [IsFiniteMeasure μ] (hn : Wide N) (hs : 0 ≤ σ) (hd : ‖d‖ ≤ (H)^14*σ)
    {Y : Warm.Tap → Slot Ω} (hy : Warm.Line μ Y) (hv : Warm.bands Y = Warm.slots (s) V)
    (hc : Warm.Costs μ Y (s) (allowanceScale N) (1/Real.sqrt N) (duoScale N σ)) (l : I) :
    ‖cubicTilt μ a t V d l‖ ≤ limitAt N (packet N σ) r t l/32 := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hh' := zero_lt_one.trans_le hh
  have hp := zero_lt_one.trans_le hn.1
  have ht := pos t
  have hd₀ : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
  have he : damping (s) l * ‖rotation a t (triangle μ V) 0 l‖ ≤ 1/(H)^148 :=
    (rotation_bound (by positivity) (hc.wheel_bound hy hv ht hd₀ (by positivity) l)).trans
      hn.triple_price
  have hu : damping (s) l * ‖2*cubicTilt μ a t V d l‖ ≤ s*σ/(H)^104/16 := by
    rw [cubicTilt,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,
      ← mul_assoc (2:ℝ),mul_left_comm]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (factor_norm _ _) zero_le_two) hd
        (norm_nonneg _) (by positivity)) zero_le_two) he
        (mul_nonneg (damping_pos _ _).le (norm_nonneg _)) (by positivity)) ?_
    have hk : 128 ≤ (H)^30 := (show 128 ≤ H by linarith only [hn.2.1]).trans
      (le_self_pow₀ hh (by decide))
    rw [← mul_div_assoc,mul_one,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ (s)*σ*(H)^118 by positivity)]
  have hx := limit_sixteenth (l:=l) (r:=r) hp hs hu
  rw [norm_mul,Complex.norm_ofNat] at hx
  linarith only [hx]

end Critical.Tangent.Cubic.Feed

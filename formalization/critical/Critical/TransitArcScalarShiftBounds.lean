import Critical.TransitArcScalarReadPairs
import Critical.TransitArcScalarPairPrice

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


open Warm (shade shade_pos shade_le)
variable {k : I} {X : Column}

theorem slices_le (hn : Wide N) (r t : ℝ) :
    plainSlice N r t ≤ cornerCost N r t 77 ∧ markedSlice N r t ≤ cornerCost N r t 18 := by
  have hp := zero_lt_one.trans_le hn.1
  have hw : (H)^100 = N := hundred hp
  have h₀ (i : ℕ) : 1/(H)^(i+100) = 1/(H)^i*(1/N) := by
    rw [pow_add,hw,one_div_mul_one_div]
  unfold plainSlice markedSlice cornerCost
  rw [mul_add,mul_add (1/(H)^18),← h₀,← h₀]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (cheaper hn (by decide)) (Real.exp_pos _).le),add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (cheaper hn (by decide)) (Real.exp_pos _).le)⟩

theorem central_bound (hs : 0 < σ) (h : PairCapAt N σ 1 (central b v σ)) :
    |b| ≤ 1/(H)^99 ∧ |v| ≤ 1/(H)^39 := by
  simp only [PairCapAt,central,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs] at h
  exact ⟨h.1,le_of_mul_le_mul_left h.2 hs⟩

theorem central_close (hn : Wide N) (hs : 0 < σ) (h : PairCapAt N σ 1 (central b v σ)) :
    ClosePair 1 N σ r t (central b v σ) (central b v σ) := by
  have hm := h.2.trans (mul_le_mul_of_nonneg_left (cheaper hn (by decide : 38 ≤ 39)) hs.le)
  refine ⟨⟨zero_le_one,le_rfl,h.1,by simpa only [one_mul] using h.1,?_⟩,
    ⟨zero_le_one,le_rfl,hm,by simpa only [one_mul] using hm,?_⟩⟩
  · rw [sub_self,norm_zero,mul_zero]
    exact (corner_pos hn r t 77).le
  rw [sub_self,norm_zero,mul_zero]
  exact mul_nonneg hs.le (corner_pos hn r t 18).le

theorem Approximates.close (hn : Wide N) (hs : 0 < σ) (hu : 0 < s) (hl : ‖L‖ ≤ 1)
    (h₀ : PairCapAt N σ 1 (central b v σ)) (h : PairCapAt N σ (shade s k) X)
    (hd : Approximates s N σ r t k X (shifted s b v σ L k)) :
    ClosePair (shade s k) N σ r t X (shifted s b v σ L k) := by
  obtain ⟨hb,hv⟩ := central_bound hs h₀
  obtain ⟨he,hf⟩ := slices_le hn r t
  have hq := (shade_pos s k).le
  have hp := shade_le hu.le k
  refine ⟨⟨hq,hp,h.1,?_,hd.1.trans he⟩,
    ⟨hq,hp,h.2.trans (mul_le_mul_of_nonneg_left (cheaper hn (by decide)) hs.le),?_,
      hd.2.trans (mul_le_mul_of_nonneg_left hf hs.le)⟩⟩
  · simpa only [shifted,central,Complex.norm_real,Real.norm_eq_abs] using hb
  simp only [shifted,central,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine (abs_sub _ _).trans ?_
  have hi : |tiltAt s L k| ≤ 4 := insertion_le hu hl k
  rw [abs_mul,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have hr := hb.trans (cheaper hn (by decide : 39 ≤ 99))
  refine (add_le_add hv (mul_le_mul (mul_le_mul_of_nonneg_left hi zero_le_two)
    hr (abs_nonneg _) (by norm_num))).trans ?_
  have hh : 0 < H := by linarith only [hn.2.1]
  refine le_trans (b:=(H)*(1/(H)^39)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right (show 9 ≤ H by linarith only [hn.2.1])
      (show 0 ≤ 1/(H)^39 by positivity)]
  exact le_of_eq (by field_simp;ring)

end Critical.Tangent.Cubic.Feed.Scalar

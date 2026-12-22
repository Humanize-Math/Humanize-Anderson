import Critical.TransitArcScalarFieldEstimate
import Critical.SpatialRestartTiltField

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

theorem NearHeat.safe_point (hn : Wide N) (h : NearHeat a (4/(H)^50)) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - main s k‖*(1+4*(s*frequency k)) ≤ s*(1/(H)^49) := by
  intro s
  have hs : 0 < s := pos t
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  let D := 4/(H)^50
  have hd : 0 ≤ D := by unfold D;positivity
  let u := a.ω k
  let v := massiveFrequency 1 k
  let x := s*frequency k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : 0 ≤ x := mul_nonneg hs.le hf
  have hg : |-s*u - -s*v| ≤ D*x := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (h k) hs.le).trans_eq (by unfold D x;ring)
  have hu : x ≤ 2*(s*u) := by
    have hh : 1+frequency k ≤ 2*u := a.lower k
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hh hs.le,hs]
  have hv : x ≤ 2*(s*v) := by
    change s*frequency k ≤ 2*(s*(1+frequency k))
    linarith only [hs,mul_nonneg hs.le hf]
  have h₀ : 272*D ≤ 1/(H)^49 := by
    have h₁ : 1088 ≤ H := by linarith only [hn.2.1]
    unfold D
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (H)^49 by positivity)]
  rw [coeff,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |2*s*Real.exp (-s*u) - 2*s*Real.exp (-s*v)| * (1+4*x) ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
  have hw := (heat_change (-s*u) (-s*v)).trans
    (mul_le_mul_of_nonneg_right hg (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*s)) (by positivity : 0 ≤ 1+4*x)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ hs.le)
  rw [neg_mul,neg_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (exp_square hx hu)
    (exp_square hx hv)) (show 0 ≤ s*D by positivity)]

theorem NearHeat.safe_delta (hn : Wide N) (h : NearHeat a (4/(H)^50)) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - main s k‖ ≤ s*(1/(H)^49) ∧
    ∀ L : Coordinates.Kinetic, ‖L‖ ≤ 1 →
      ‖coeff a t k - main s k‖ * |metricSymbol L k| ≤ 1/(H)^49 := by
  intro s
  have hs : 0 < s := pos t
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hh := h.safe_point hn t k
  constructor
  · exact (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (by positivity : 0 ≤ 4*(s*frequency k)))).trans hh
  intro L hl
  have he : |metricSymbol L k| ≤ 4*frequency k := by
    refine (LinearFlow.Meter.symbol_cost L k).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hl hf]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left he hs.le)
    (show s*(4*frequency k) ≤ 1+4*(s*frequency k) by linarith)) (norm_nonneg _)).trans hh

theorem NearHeat.safe_double (hn : Wide N) (h : NearHeat a (4/(H)^50)) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - main s k‖ ≤ weight s k*(1/(H)^49) ∧
    ‖coeff a t 0 - main s 0‖ ≤ weight s k*(1/(H)^49) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw := mul_le_mul_of_nonneg_right (warm_small (pos t).le k)
    (by positivity : 0 ≤ 1/(H)^49)
  exact ⟨(h.safe_delta hn t k).1.trans hw,(h.safe_delta hn t 0).1.trans hw⟩

theorem NearHeat.safe_inserted (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (t : ℝ) (k : I) :
    ‖(main (radiusTime t) k - coeff a t k) * (σ:ℂ)*metricSymbol L k‖ ≤ σ*(1/(H)^49) := by
  rw [norm_mul,norm_mul,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left ((ha.safe_delta hn t k).2 L hl) hs)

theorem MeanSlice.safe_fields (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (h : MeanSlice μ V N σ r t t L) (k : I) :
    ‖ordinaryField μ V a t k‖ ≤ 12*(1/(H)^91) ∧
    ‖linearField μ V a t σ L k‖ ≤ σ*(14*(1/(H)^28)+12*((H)^14*Real.exp (r-t))) := by
  constructor
  · have h₀ := apply_shade_square (h 0).1 a
    have h₁ := apply_shade_square (h k).1 a
    unfold ordinaryField
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul (2:ℂ),Complex.norm_ofNat,Complex.norm_ofNat]
    linarith only [h₀,h₁]
  let q := coeff a t k * (Feed.B μ V k + (σ:ℂ)*metricSymbol L k)
  let d := ((main (radiusTime t) k:ℂ) - coeff a t k) * (σ:ℂ)*metricSymbol L k
  have h₀ := apply_shade_square (h 0).2 a
  have h₁ := apply_shade_square (h k).2 a
  simp only [mean_symbol_zero,Complex.ofReal_zero,mul_zero,add_zero,sub_self] at h₀
  simp only [sub_self,add_zero] at h₁
  have h₂ := (ha.safe_inserted hn hs hl t k).trans (mul_le_mul_of_nonneg_left
    (cheaper hn (by decide : 28 ≤ 49)) hs)
  rw [show linearField μ V a t σ L k =
    4*(coeff a t 0 * Feed.B μ V 0)+2*q+2*d by unfold linearField kineticField q d;ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul (4:ℂ),norm_mul (2:ℂ),norm_mul (2:ℂ),Complex.norm_ofNat,Complex.norm_ofNat]
  unfold q d
  linarith only [h₀,h₁,h₂]

namespace Tilt
variable {u : ℝ}

theorem safe_beam_price (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (ht : u-t ≤ H)
    (h : MeanSlice μ V N σ r u t L) (k : I) :
    ‖zed μ V a t k‖ ≤ 8*(1/(H)^91) ∧
    ‖edge μ V a t σ L k‖ ≤ 18*σ*lag N r t := by
  constructor
  · have h₀ := apply_shade_square (h 0).1 a
    have h₁ := apply_shade_square (h k).1 a
    rw [zed,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₀))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  let q := coeff a t k * (Feed.B μ V k + (σ:ℂ)*metricSymbol L k)
  let z := ((main (radiusTime t) k:ℂ) - coeff a t k) * (σ:ℂ)*metricSymbol L k
  have h₀ := apply_shade_square (lag_price hn hs ht h 0) a
  have h₁ := apply_shade_square (lag_price hn hs ht h k) a
  simp only [symbol_nil,Complex.ofReal_zero,mul_zero,add_zero] at h₀
  have hh : 0 < H := by linarith only [hn.2.1]
  have he : ‖z‖ ≤ σ*(1/(H)^49) := by
    unfold z
    rw [norm_mul,norm_mul,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
      Complex.norm_real,Real.norm_eq_abs]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left ((ha.safe_delta hn t k).2 L hl) hs)
  have h₂ : ‖z‖ ≤ σ*lag N r t := he.trans (mul_le_mul_of_nonneg_left
    ((cheaper hn (by decide : 27 ≤ 49)).trans
      (le_add_of_nonneg_right (by positivity))) hs)
  rw [show edge μ V a t σ L k =
    2*((coeff a t 0 * Feed.B μ V 0)+q+z) by unfold edge bee blade q z;ring]
  rw [norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

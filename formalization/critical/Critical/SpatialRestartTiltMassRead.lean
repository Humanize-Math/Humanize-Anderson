import Critical.SpatialRestartTiltMassRate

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

namespace Drift
open LinearFlow.Meter.Trace
open Shield.Alarm.Mass (continuum)
variable {b v : ℝ}

theorem combined (hn : Wide N) (ha : NearHeat a (4*(H)/N)) (ht : radiusTime t ≤ 1/N)
    (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (hp : Series μ a t V)
    (hq : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (hr : PairReadings μ V N σ r t L)
    (hz : radiusTime t * ‖Z μ V 0‖ ≤ 1/(H)^99)
    (hb : radiusTime t * ‖Feed.B μ V 0‖ ≤ σ*(1/(H)^29)) :
    let b := base μ V
    let v := mark μ V σ
    ‖(radiusTime t:ℂ)*(center μ a t V + P μ a t V 0 * Z μ V 0) -
      ((2*continuum*b:ℝ):ℂ)‖ ≤ price*plainSlice N r t ∧
    ‖(radiusTime t:ℂ)*Feed.raw μ a t V 0 - ((σ*direction b v L:ℝ):ℂ)‖ ≤
      σ*(price*markedSlice N r t) := by
  intro b v
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw := (read_pairs hn hq 0).1
  rw [hr.1] at hw
  obtain ⟨hb₀,hv₀⟩ := central_bound hs hw
  have hd := compare_plain hn ha ht hb₀ hp.ordinary (r:=r) (fun k => (hr.2 k).1.1)
  have he := compare_marked hn ha ht hs hl hb₀ hv₀ hp (r:=r) (fun k => (hr.2 k).1.2)
  obtain ⟨hx,hy⟩ := back_zero (a:=a) (r:=r) hn hs.le hz hb
  constructor
  · rw [mul_add,add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add hd hx).trans ?_)
    unfold price
    linarith only [show 0 ≤ plainSlice N r t by unfold plainSlice;positivity]
  rw [mul_sub] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((radiusTime t:ℂ)*(2*P μ a t V 0 * Feed.B μ V 0)+((σ*direction b v L:ℝ):ℂ)) _).trans ?_
  rw [add_sub_cancel_right,← sub_sub]
  exact (add_le_add he hy).trans_eq (by unfold price;ring)

theorem real_price {z : ℂ} {b : ℝ} (h : ‖(s:ℂ)*z - (b:ℂ)‖ ≤ d) :
    |s*z.re-b| ≤ d := by
  have he := (Complex.abs_re_le_norm _).trans h
  simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using he

def Test (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (N σ r t : ℝ) (L : Coordinates.Kinetic) : Prop :=
  let b := base μ V
  let v := mark μ V σ
  |radiusTime t * (center μ a t V + P μ a t V 0 * Z μ V 0).re -
      2*continuum*b| ≤ price*plainSlice N r t ∧
  |radiusTime t * Cubic.force μ a t V 0 / σ - direction b v L| ≤ price*markedSlice N r t

theorem real_test (hn : Wide N) (ha : NearHeat a (4*(H)/N)) (ht : radiusTime t ≤ 1/N)
    (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (hp : Series μ a t V)
    (hq : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (hr : PairReadings μ V N σ r t L)
    (hz : radiusTime t * ‖Z μ V 0‖ ≤ 1/(H)^99)
    (hb : radiusTime t * ‖Feed.B μ V 0‖ ≤ σ*(1/(H)^29)) : Test μ a V N σ r t L := by
  obtain ⟨h₁,h₂⟩ := combined hn ha ht hs hl hp hq hr hz hb
  refine ⟨real_price h₁,?_⟩
  have he : Cubic.force μ a t V 0 = (Feed.raw μ a t V 0).re := by
    rw [Cubic.force,TwoLoop.Return.Difference.Fourth.even_zero]
    rfl
  rw [he,show radiusTime t * (Feed.raw μ a t V 0).re / σ -
      direction (base μ V) (mark μ V σ) L =
      (radiusTime t * (Feed.raw μ a t V 0).re -
        σ * direction (base μ V) (mark μ V σ) L)/σ by field_simp,
    abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_comm _ σ]
  exact real_price h₂

end Drift
end Critical.Tangent.Cubic.Feed.Scalar


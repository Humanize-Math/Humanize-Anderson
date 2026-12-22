import Critical.SpatialRestartTiltTravel
import Critical.SpatialRestartTiltReflect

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
open Ordered (tiers Tiny)
open Set
variable {m : I} {tick : ℕ → ℝ} {a₀ a₁ n : ℕ} {f : ℝ}


theorem Initial.of_legs
    (hc : ∀ i j k l : I, leg s i * leg s j * leg s k * leg s l *
      ‖d2 μ (V i j) (V k l)‖ ≤ σ/(H)^92) : Initial μ V N σ s := by
  intro k i j l m h
  rw [← h.legs,← mul_assoc (leg s i * leg s j),← div_eq_mul_one_div]
  exact hc i j l m

theorem close {X : Column} {b v : ℝ} (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (hf : shade (radiusTime u) k * ‖X.1 + X.1 - 2*(central b v σ).1‖ ≤ plainSlice N r u/1000)
    (hg : shade (radiusTime u) k * ‖X.2 + X.2 - 2*(central b v σ).2 +
      skew (radiusTime u) σ L k * (X.1+X.1)‖ ≤ σ*markedSlice N r u/1000) :
    Approximates (radiusTime u) N σ r u k X (shifted (radiusTime u) b v σ L k) := by
  let Y := shifted (radiusTime u) b v σ L k
  let q := shade (radiusTime u) k
  let w := skew (radiusTime u) σ L k
  have hw : ‖w‖ ≤ 8*σ := skew_bound hs hl (pos u) k
  have hp : 0 < q := shade_pos _ _
  have hx : X.1 + X.1 - 2*(central b v σ).1 = 2*(X.1 - Y.1) := by
    change X.1 + X.1 - 2*b = 2*(X.1 - b)
    ring
  have hy : X.2 + X.2 - 2*(central b v σ).2 + w*(X.1+X.1) =
      2*(X.2 - Y.2 + w*(X.1 - Y.1)) := by
    unfold Y w shifted central skew
    push_cast
    ring
  rw [hx,norm_mul,Complex.norm_ofNat] at hf
  rw [hy,norm_mul,Complex.norm_ofNat] at hg
  have h₀ : plainSlice N r u ≤ markedSlice N r u :=
    add_le_add (cheaper hn (by decide)) (mul_le_mul_of_nonneg_right
      (cheaper hn (by decide)) (Real.exp_pos _).le)
  have he : 0 ≤ q*‖X.1-Y.1‖ := mul_nonneg hp.le (norm_nonneg _)
  have h₁ : q*‖w*(X.1-Y.1)‖ ≤ 8*σ*(q*‖X.1-Y.1‖) := by
    rw [norm_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_right hw he
  constructor
  · change q*‖X.1 - Y.1‖ ≤ _
    unfold q at *
    linarith only [hf,he]
  change q*‖X.2 - Y.2‖ ≤ _
  have h₂ := norm_sub_le (X.2-Y.2+w*(X.1-Y.1)) (w*(X.1-Y.1))
  rw [add_sub_cancel_right] at h₂
  unfold q at *
  linarith only [hg,h₁,mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left hf hs,
    mul_le_mul_of_nonneg_left h₀ hs,mul_nonneg hs he]

theorem Along.read [IsProbabilityMeasure μ] (p : Along μ Y tick a a₀ a₁ f N σ r u L)
    (hr : r ≤ u) (hm : Monotone tick)
    (hi : start N r u ∈ Icc (tick n) (tick (n+1))) (hj : u ∈ Icc (tick a₁) (tick (a₁+1)))
    (hn₀ : a₀ ≤ n) (hn₁ : n ≤ a₁) (hn₂ : start N r u = r → n = a₀)
    (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (htiny : Tiny f N)
    (hc : ((Finset.Ico a₀ a₁).card:ℝ) ≤ N^2/8)
    (he : Flipped μ (Y a₁ u))
    (hv : ∀ᵐ z ∂μ, conj ((Y a₁ u 0 0).value z) = (Y a₁ u 0 0).value z)
    (ht : ∀ᵐ z ∂μ, conj ((Y a₁ u 0 0).tangent z) = (Y a₁ u 0 0).tangent z) :
    PairReadings μ (Y a₁ u) N σ r u L := by
  let V := Y a₁ u
  let b := base μ V
  let v := mark μ V σ
  have h₀ := center_eq (V:=V) hs hv ht
  refine ⟨h₀,?_⟩
  intro k
  have h₁ : port μ V 0 0 0 0 = central b v σ := h₀
  have h₂ {i j l m : I} (h : Layout k i j l m)
      (hsym : port μ V (-i) (-j) (-l) (-m) = port μ V i j l m) :
      Approximates (radiusTime u) N σ r u k (port μ V i j l m)
        (shifted (radiusTime u) b v σ L k) := by
    have h₃ := p.finish hr hm hi hj hn₀ hn₁ hn₂ hn hs.le hl ha htiny hc h
    change shade (radiusTime u) k * ‖plainError μ V i j l m‖ ≤ _ ∧
      shade (radiusTime u) k * ‖markedError μ V (radiusTime u) σ L k i j l m‖ ≤ _ at h₃
    rw [plainError,markedError,h₁,hsym] at h₃
    exact close hn hs.le hl h₃.1 h₃.2
  obtain ⟨h₄,h₅,h₆,h₇⟩ := he.reverse k
  exact ⟨h₂ (.row k) h₄,h₂ (.left k) h₅,h₂ (.right k) h₆,h₂ (.offset k) h₇⟩
end Tilt
end Critical.Tangent.Cubic.Feed.Scalar


import Critical.SpatialRestartTiltRecord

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
variable {m : I}

private theorem conj_avg {X : Ω → ℂ} (h : ∀ᵐ z ∂μ, conj (X z) = X z) :
    conj (avg μ X) = avg μ X := by
  rw [avg,← integral_conj]
  exact integral_congr_ae h

private theorem conj_pair {X Y : Ω → ℂ} (h : ∀ᵐ z ∂μ, conj (X z) = X z)
    (g : ∀ᵐ z ∂μ, conj (Y z) = Y z) : conj (pair μ X Y) = pair μ X Y := by
  have he : ∀ᵐ z ∂μ, conj ((X*Y) z) = (X*Y) z := by
    filter_upwards [h,g] with z hz hz'
    rw [Pi.mul_apply,map_mul,hz,hz']
  rw [pair,map_sub,map_mul,conj_avg h,conj_avg g,conj_avg he]

theorem center_eq (hs : 0 < σ)
    (hv : ∀ᵐ z ∂μ, conj ((V 0 0).value z) = (V 0 0).value z)
    (ht : ∀ᵐ z ∂μ, conj ((V 0 0).tangent z) = (V 0 0).tangent z) :
    line μ V 0 0 = central (base μ V) (mark μ V σ) σ := by
  have h₀ : conj (Feed.plain μ V 0 0) = Feed.plain μ V 0 0 := conj_pair hv hv
  have h₁ : conj (Feed.marked μ V 0 0) = Feed.marked μ V 0 0 := by
    rw [Feed.marked,d2,map_add,conj_pair ht hv,conj_pair hv ht]
  apply Prod.ext
  · exact (Complex.conj_eq_iff_re.mp h₀).symm
  change Feed.marked μ V 0 0 = (σ:ℂ)*((mark μ V σ):ℂ)
  rw [mark,Complex.ofReal_div,Complex.conj_eq_iff_re.mp h₁,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

def Flipped (μ : Measure Ω) (V : Channels Ω) := ∀ i j : I, Same μ (V i j) (V (-j) (-i))

theorem Flipped.diag (h : Flipped μ V) (a : RealAxis.HeatSymbol) (t : ℝ)
    (ha : ∀ k : I, a.ω (-k) = a.ω k) : Parity μ V a t := by
  refine ⟨?_,?_,?_⟩
  · intro k
    unfold coeff multiplier
    rw [ha]
  · intro k
    exact (same_avg (h k k).left).symm
  intro k
  exact (same_avg (h k k).right).symm

theorem Flipped.swap (h : Flipped μ V) (i j l m : I) :
    port μ V i j l m = port μ V (-j) (-i) (-m) (-l) :=
  Prod.ext (same_pair (h i j).left (h l m).left) ((h i j).second (h l m))

theorem Flipped.reverse (h : Flipped μ V) (k : I) :
    port μ V (-0) (-k) (-k) (-0) = port μ V 0 k k 0 ∧
    port μ V (-0) (-k) (-0) (-(-k)) = port μ V 0 k 0 (-k) ∧
    port μ V (-k) (-0) (-(-k)) (-0) = port μ V k 0 (-k) 0 ∧
    port μ V (-0) (-0) (-k) (-k) = port μ V 0 0 k k := by
  refine ⟨?_,?_,?_,(h.swap 0 0 k k).symm⟩
  · exact (second_swap μ _ _).trans (h.swap 0 k k 0).symm
  · rw [neg_zero,neg_neg]
    exact second_swap μ _ _
  rw [neg_zero,neg_neg]
  exact second_swap μ _ _
end Tilt
end Critical.Tangent.Cubic.Feed.Scalar


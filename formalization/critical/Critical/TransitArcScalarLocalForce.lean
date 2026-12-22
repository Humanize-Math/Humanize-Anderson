import Critical.TransitArcScalarDisperse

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


open Warm (shade shade_pos shade_le smooth)
open TwoLoop.Return.Difference.Fourth (remainder)
open Set
local notation "RealModes₀" => I → ℝ
variable {u D : ℝ} {F : RealModes₀} {k : I}

/-- Bounds on the instantaneous force in the two coordinates used for the mean. -/
def LocalForce (F : I → ℝ) (s D : ℝ) : Prop :=
  ‖Match.project F‖ ≤ D ∧ ∃ c ≤ D, Cubic.Variation (smooth s F) s s c

theorem LocalForce.price (hs : 0 ≤ s) (hu : s ≤ u) (hv : u ≤ 1)
    (h : LocalForce F s D) (k : I) :
    shade u k^2*(u * |remainder F k|) ≤ 4160*D := by
  obtain ⟨hp,c,hc,h⟩ := h
  have he : |remainder F k| ≤ |F k-F 0| + |metricSymbol (Match.project F) k| := by
    change |F k-F 0- -metricSymbol (Match.project F) k| ≤ _
    rw [sub_neg_eq_add]
    exact abs_add_le _ _
  have hx := smooth_future hs hu hv h k
  have hy := marked_future (hs.trans hu) hp k
  have hz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (hs.trans hu)) (sq_nonneg (shade u k))
  linarith only [hx,hy,hz,hc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {i j : ℕ} {f g : ℕ → ℝ → E} {W : ℝ}

theorem weighted_integrate (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j) (hw : 0 < W)
    (hf : Each tick i j r t (fun l x => HasDerivAt (f l) (g l x) x ∧ W * ‖g l x‖ ≤ D)) :
    W*‖f j t - f i r‖ ≤ D*(t-r) + W*jumps tick f i j := by
  have hd (x : ℝ) : HasDerivAt (fun y => y*(D/W)) (D/W) x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const (D/W)
  have he := mesh_price (Y:=f) (F:=g) hm hi hj hs hn hd (fun l hl x hx hu =>
    ⟨(hf l hl x hx hu).1,(le_div_iff₀ hw).mpr (by rw [mul_comm];exact (hf l hl x hx hu).2)⟩)
  refine (mul_le_mul_of_nonneg_left he hw.le).trans_eq ?_
  field_simp
  ring

end Critical.Tangent.Cubic.Feed.Scalar

import Critical.TransitArcSourceSlope

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

def raw (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) (k : I) :=
  ∑' l, coeff a t l * meanSource μ V k l

def gap (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k l : I) :=
  d2 μ (V k l) (V l k) - d2 μ (V 0 l) (V l 0) + factor a t * d * C μ V l

def edge (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k : I) :=
  remain (P μ a t V k) (P μ a t V 0) (B μ V k) (B μ V 0) d (mark μ a t V)

def change (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k : I) :=
  raw μ a t V k - raw μ a t V 0 + speedAt μ a t V * d

structure Series (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) : Prop where
  ordinary : Summable (fun l => coeff a t l * C μ V l)
  tangent : ∀ k, Summable (fun l => coeff a t l * meanSource μ V k l)

theorem Series.connected (h : Series μ a t V) (k : I) :
    HasSum (fun l => coeff a t l * d2 μ (V k l) (V l k))
      (raw μ a t V k - 2*P μ a t V k*B μ V k) := by
  refine ((h.tangent k).hasSum.sub (hasSum_ite_eq k (2*P μ a t V k*B μ V k))).congr_fun ?_
  intro l
  by_cases hl : l = k
  · subst l
    simp only [meanSource,P,Z,B,if_true]
    ring
  simp [meanSource,hl]

theorem Series.split (h : Series μ a t V) (d : ℂ) (k : I) :
    HasSum (fun l => coeff a t l * gap μ a t V d k l)
      (change μ a t V d k - edge μ a t V d k) := by
  have hh : HasSum (fun l => coeff a t l * C μ V l) (center μ a t V) := h.ordinary.hasSum
  have he := ((h.connected k).sub (h.connected 0)).add (hh.mul_left (factor a t * d))
  convert he using 1
  · funext l
    unfold gap
    ring
  unfold change edge remain speedAt
  ring

end Critical.Tangent.Cubic.Feed

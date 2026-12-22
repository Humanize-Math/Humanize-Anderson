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


variable {A B W : ℝ} {x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : Column}

theorem DoubleBound.add (h : DoubleBound A N σ r t x₀ y₀)
    (g : DoubleBound B N σ r t x₁ y₁) :
    DoubleBound (A+B) N σ r t (x₀+x₁) (y₀+y₁) := by
  constructor
  · rw [Prod.fst_add,Prod.fst_add,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.1 g.1)
  rw [Prod.snd_add,Prod.snd_add,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.2 g.2)

theorem double_merge (hn : Wide N) (hs : 0 ≤ σ) (hw : 0 ≤ W)
    (h₀ : DoubleBound W N σ r t x₀ y₀)
    (h₁ : DoubleBound W N σ r t x₁ y₀)
    (h₂ : DoubleBound W N σ r t x₂ y₀)
    (h₃ : DoubleBound W N σ r t x₃ y₃) :
    let X := x₀+x₁+(x₂+x₂)+(x₃+x₃)
    let Y := y₀+y₀+(y₀+y₀)+(y₃+y₃)
    ‖X.1-Y.1‖ ≤ cornerCost N r t 124*W ∧
    ‖X.2-Y.2‖ ≤ σ*(cornerCost N r t 114*W) := by
  intro X Y
  have he := ((h₀.add h₁).add (h₂.add h₂)).add (h₃.add h₃)
  constructor
  · refine he.1.trans ?_
    have hc := corner_absorb (t:=t) (r:=r) hn (by decide : 124+1 ≤ 125)
      (by linarith only [hn.2.1] : 30 ≤ H)
    linarith only [mul_le_mul_of_nonneg_right hc hw]
  refine he.2.trans ?_
  have hc := corner_absorb (t:=t) (r:=r) hn (by decide : 114+1 ≤ 115)
    (by linarith only [hn.2.1] : 60 ≤ H)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hs hw)]

end Critical.Tangent.Cubic.Feed.Scalar

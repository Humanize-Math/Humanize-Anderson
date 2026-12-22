import Critical.TransitArcScalarMassToll
import Critical.TransitArcScalarMassReverse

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


open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}

def MassRates (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (i j : ℕ) (N σ r y : ℝ) :=
  Each tick i j r y (fun n t => ∃ a b,
    HasDerivAt (massPlain μ U n) a t ∧ HasDerivAt (massLinear μ U σ n) b t ∧
    |radiusTime t*a - 2*expectedMass μ U n t| ≤ cornerCost N r t 76 ∧
    |radiusTime t*b - 2*expectedTilt μ U σ n t| ≤ cornerCost N r t 15)

theorem model_deriv_price {D : Coordinates.Kinetic}
    (hn : Wide N) (hl : ‖L‖ ≤ 1) (hd : ‖D‖ ≤ 1/(H)^35)
    (hb : |b| ≤ 1/(H)^99) (hg : |β| ≤ cornerCost N r t 91)
    (hv : |ν| ≤ cornerCost N r t 17) :
    |massTilt β ν L - 3/8*trMark D*continuum*b| ≤ cornerCost N r t 15 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hc := (mul_le_mul hd hb (abs_nonneg _) (by positivity)).trans
    (corner_constant hn (by decide : 16+100 ≤ 35+99) r t)
  have he := hg.trans (corner_le hn (by decide : 16 ≤ 91) r t)
  have hu := hv.trans (corner_le hn (by decide : 16 ≤ 17) r t)
  refine (abs_sub _ _).trans ((add_le_add (mass_tilt_price hl β ν)
    (trace_product D b)).trans ?_)
  linarith only [he,hu,hc,corner_absorb (r:=r) (t:=t) hn (by decide : 15+1 ≤ 16)
    (by linarith only [hn.2.1] : 5 ≤ H)]

theorem Following.correctable [IsProbabilityMeasure μ] (h : Following μ U a tick a₀ m N σ r y)
    (hc : Comparison μ U tick a₀ m N σ r y f)
    (hr : MassRates μ U tick a₀ m N σ r y) :
    Correctable (massPlain μ U) (expectedMass μ U) tick a₀ m N r y 75 ∧
    Correctable (massLinear μ U σ) (expectedTilt μ U σ) tick a₀ m N r y 14 := by
  have he (n) (hn : n ∈ Icc a₀ m) (t) (ht : t ∈ Icc (tick n) (tick (n+1)))
      (hu : t ∈ Icc r y) :
      (∃ u v, HasDerivAt (massPlain μ U n) u t ∧ HasDerivAt (expectedMass μ U n) v t ∧
        |radiusTime t*u-2*expectedMass μ U n t| + |v| ≤ cornerCost N r t 75) ∧
      (∃ u v, HasDerivAt (massLinear μ U σ n) u t ∧ HasDerivAt (expectedTilt μ U σ n) v t ∧
        |radiusTime t*u-2*expectedTilt μ U σ n t| + |v| ≤ cornerCost N r t 14) := by
    obtain ⟨p,q,hp,hq,h₀,h₁⟩ := hr n hn t ht hu
    have hh := h.loops n hn t ht hu
    have hm := h.readings n hn t ht hu
    have hs := hc.size n hn t ht hu
    have hl := h.directions.small n hn t ht hu
    obtain ⟨D,hD,hd⟩ := h.directions.rate n hn t ht hu
    have hb := base_deriv hh
    have hv := mark_deriv hh σ
    have ht₀ := third_cap hc.wide hc.positive.le hu.1 (h.tiers n hn t ht hu)
    obtain ⟨hg,hv₀⟩ := hm.center.rates hc.wide hc.positive hs ht₀ hm.pairs.1 a
    refine ⟨⟨p,_,hp,hb.const_mul continuum,?_⟩,
      ⟨q,_,hq,mass_tilt_deriv hb hv hD,?_⟩⟩
    · have hβ := (mass_model_price _).trans hg
      exact (add_le_add h₀ hβ).trans (by rw [add_comm]; exact corner_combine hc.wide (by decide) r t)
    exact (add_le_add h₁ (model_deriv_price hc.wide hl hd hs.1 hg hv₀)).trans
      (corner_combine hc.wide (by decide) r t)
  exact ⟨fun n hn t ht hu => (he n hn t ht hu).1,fun n hn t ht hu => (he n hn t ht hu).2⟩

end Critical.Tangent.Cubic.Feed.Scalar

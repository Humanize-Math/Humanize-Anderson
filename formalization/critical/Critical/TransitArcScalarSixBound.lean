import Critical.TransitArcScalarShiftBounds
import Critical.TransitArcScalarConnectors
import Critical.TransitArcScalarDoubleAdd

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


open Warm (shade)

def PairError (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (N σ r t : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  let s := radiusTime t
  let X := sixPairs μ V a t k
  let Y := principal s (base μ V) (mark μ V σ) σ L k
  ‖X.1-Y.1‖ ≤ cornerCost N r t 124*weight s k ∧
  ‖X.2-Y.2‖ ≤ σ*(cornerCost N r t 114*weight s k)

theorem PairReadings.six (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (ha : NearHeat a (4*(H)/N)) (hc : ∀ k, coeff a t (-k) = coeff a t k)
    (h : PairReadings μ V N σ r t L) (k : I) :
    PairError μ a V N σ r t L k := by
  let s := radiusTime t
  let b := base μ V
  let v := mark μ V σ
  let X := shifted s b v σ L k
  let Y := central b v σ
  obtain ⟨hb,hk,h₁,h₂,h₃⟩ := read_pairs hn ht k
  have hh : line μ V 0 0 = Y := h.1
  rw [hh] at hb
  obtain ⟨he,hf,hg,hz⟩ := h.2 k
  have hp := pos t
  have hm := he.close hn hs hp hl hb hk
  have hu := hf.close hn hs hp hl hb h₁
  have hv := hg.close hn hs hp hl hb h₂
  have hx := hz.close hn hs hp hl hb h₃
  have hw := (weight_pos hp k).le
  obtain ⟨h₀,h₄⟩ := heat_double a t k
  obtain ⟨h₅,h₆⟩ := ha.double hn t k
  have h₇ := central_close (r:=r) (t:=t) hn hs hb
  have h₈ := double_merge hn hs.le hw (hu.cross_bound hn hs.le hw hv h₀ h₅)
    (hm.cross_bound hn hs.le hw hm h₀ h₅) (hx.cross_bound hn hs.le hw hm h₀ h₅)
    (h₇.cross_bound hn hs.le hw hm h₄ h₆)
  have heq : principal s b v σ L k =
      (main s k:ℂ) • cross X X + (main s k:ℂ) • cross X X +
        ((main s k:ℂ) • cross X X + (main s k:ℂ) • cross X X) +
        ((main s 0:ℂ) • cross Y X + (main s 0:ℂ) • cross Y X) := by
    change (4*(main s k:ℂ)) • cross X X + (2*(main s 0:ℂ)) • cross Y X = _
    rw [show (4:ℂ)=2+2 by norm_num,add_mul,two_mul,two_mul,add_smul,add_smul,add_smul]
  unfold PairError
  dsimp only
  unfold s b v at heq
  rw [heq]
  simp only [sixPairs,hc,hh,two_mul,add_smul]
  exact h₈

end Critical.Tangent.Cubic.Feed.Scalar

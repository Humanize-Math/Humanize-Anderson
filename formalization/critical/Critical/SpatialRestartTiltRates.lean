import Critical.SpatialRestartTiltPhase
import Critical.TransitArcScalarReadPairs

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
open Ordered (tiers raw_three linear_three width tube)
variable {m w : I}

def cash (N r t : ℝ) (i j : ℕ) := 1/(Origin.root N)^i + 1/(Origin.root N)^j * Real.exp (r-t)

theorem port_rate (hn : Wide N)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Shape k i j l m) :
    PairCapAt N σ (shade (radiusTime t) k) (port μ V i j l m) := by
  rw [← h.legs]
  exact read_second hn ht i j l m

theorem elbow_rate [IsProbabilityMeasure μ] (hn : Wide N)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Shape k i j l m) (w : I) :
    let s := radiusTime t
    let x := elbow μ V i j l m w
    shade s w * shade s k * ‖x.1‖ ≤ s * (4*cash N r t 197 149) ∧
    shade s w * shade s k * ‖x.2‖ ≤ s * (σ*(4*cash N r t 137 89)) := by
  intro s x
  have he := ht.read (α:=Fin 3) (by decide) (by decide) ![i,l,w] ![j,w,m]
  have hw : width s 3 = s := by
    have hu : 0 < s := pos t
    unfold width
    field_simp
    ring
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hu : 1/Real.sqrt N = 1/(H)^50 := by
    unfold Origin.root
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    norm_num
  have h₀ : (H)*(1/Real.sqrt N)^3*Ordered.factor (H) (1/Real.sqrt N) r t 3 =
      4*cash N r t 197 149 := by
    rw [Ordered.factor,if_pos (le_refl 3),hu,cash,Ordered.grow]
    field_simp
    ring
  have h₁ : (H)*duoScale N σ*(1/Real.sqrt N)^(3-1)*Ordered.factor (H) (1/Real.sqrt N) r t 3 =
      σ*(4*cash N r t 137 89) := by
    rw [Ordered.factor,if_pos (le_refl 3),hu,duoScale,cash,Ordered.grow]
    field_simp
    ring
  have h₃ : tube s ![i,l,w] ![j,w,m] = shade s w * shade s k := by
    rw [tube,Fin.prod_univ_three,← h.legs]
    change leg s i*leg s j*(leg s l*leg s w)*(leg s w*leg s m) = _
    rw [shade]
    ring
  unfold s at hw h₃
  simp only [Fintype.card_fin,hw,h₀,h₁,h₃,raw_three,linear_three] at he
  exact he

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar


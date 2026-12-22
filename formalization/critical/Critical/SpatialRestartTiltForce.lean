import Critical.SpatialRestartTiltSource
import Critical.SpatialRestartTiltBudget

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
open Ordered (tiers)
variable {m w : I}

theorem residual [IsProbabilityMeasure μ] {z : Column} (hn : Wide N) (hs : 0 ≤ σ)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Shape k i j l m) (hr : HasSum (fun w => coeff a t w • force μ V i j l m w) z) :
    shade (radiusTime t) k * ‖z.1‖ ≤ (H)*(4*cash N r t 197 149) ∧
    shade (radiusTime t) k * ‖z.2‖ ≤ (H)*(σ*(4*cash N r t 137 89)) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  refine column_sum hn hr (by unfold cash;positivity) (by unfold cash;positivity) ?_
  intro w s
  obtain ⟨hl,hu⟩ := elbow_rate hn ht h w
  obtain ⟨hl',hu'⟩ := elbow_rate hn ht h.swap w
  rw [mul_assoc,mul_comm (radiusTime t)] at hl hu hl' hu'
  exact ⟨merge hl hl',merge hu hu'⟩

theorem residual_move {x y z : Column} (hn : Wide N) (hs : 0 ≤ σ)
    (ht : Smooth μ V (radiusTime t) N σ)
    (h : Shape k i j l m)
    (hx : HasSum (fun w => coeff a t w • force μ V i j l m w) x)
    (hy : HasSum (fun w => coeff a t w • force μ V (-i) (-j) (-l) (-m) w) y)
    (hz : HasSum (fun w => coeff a t w • force μ V 0 0 0 0 w) z) :
    let s := radiusTime t
    shade s k * ‖(bend x y z).1‖ ≤ (H)*(146*(s*frequency k)*(1/(H)^149)) ∧
    shade s k * ‖(bend x y z).2‖ ≤ (H)*(146*(s*frequency k)*(σ*(1/(H)^89))) := by
  intro s
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : HasSum (fun w => coeff a t w • bend (force μ V i j l m w)
      (force μ V (-i) (-j) (-l) (-m) w) (force μ V 0 0 0 0 w)) (bend x y z) := by
    simp only [bend,two_smul,smul_add,smul_sub]
    exact (hx.add hy).sub (hz.add hz)
  have hc : 0 ≤ frequency k := squareSum_nonneg _
  have hu : 0 < s := pos _
  refine column_sum hn hw (by positivity) (by positivity) ?_
  intro w
  have he (v b c r f g : Column) :
      bend (v+r) (b+f) (c+g) = bend v b c + bend r f g := by
    unfold bend; abel
  obtain ⟨hl,hu⟩ := ht.third k i j l m h w
  obtain ⟨hl',hu'⟩ := ht.third k l m i j h.swap w
  simp only [force,he,Prod.fst_add,Prod.snd_add]
  rw [← mul_assoc (146*_) _ (radiusTime t)] at hl hu hl' hu'
  exact ⟨merge hl hl',merge hu hu'⟩

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar


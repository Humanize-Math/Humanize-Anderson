import Critical.SpatialRestartTiltPhase
import Critical.TransitArcLoopTap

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
open Warm
open TwoLoop.Return.Difference.Fourth (character)
local notation "χ" => compactTorusCharacter 1
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
variable {m w : I} {A C : ℝ} {U : Tap → Slot Ω}
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024

local instance restartTiltTapVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

def Spanned (F : Tap → Tap → Tap → ℂ) : Prop :=
  (∀ a b, Represent (E:=Fiber) (fun v => F v a b)) ∧
  (∀ a b, Represent (E:=Fiber) (fun v => F a v b)) ∧
  (∀ a b, Represent (E:=Fiber) (fun v => F a b v))

theorem ordinary_span [IsFiniteMeasure μ] (h : Line μ U) :
    Spanned (fun a b c => triple μ (U a).value (U b).value (U c).value) := by
  have hh (b c : Tap) :
      Represent (E:=Fiber) (fun a => triple μ (U a).value (U b).value (U c).value) :=
    h.top.three_rep le_top (((h.evaluate b).bounded).mono_exponent
      (show (1:ℝ≥0∞) ≤ ∞ from le_top)) (h.evaluate c).bounded
  refine ⟨hh,fun a b => ?_,fun a b => ?_⟩
  · simp_rw [triple_swap μ (U a).value]
    exact hh a b
  simp_rw [triple_tail μ (U a).value (U b).value,triple_swap μ (U a).value]
  exact hh a b

theorem marked_span [IsFiniteMeasure μ] (h : Line μ U) :
    Spanned (fun a b c => d3 μ (U a) (U b) (U c)) := by
  refine ⟨fun b c => h.mark₃ (h.evaluate b) (h.evaluate c),fun a b => ?_,fun a b => ?_⟩
  · simp_rw [d3_swap μ (U a)]
    exact h.mark₃ (h.evaluate _) (h.evaluate _)
  simp_rw [d3_cycle μ (U a) (U b)]
  exact h.mark₃ (h.evaluate _) (h.evaluate _)

def modes (i : I) := ![i,-i,0]
def factors : Fin 3 → ℂ := ![1,1,-2]

variable {F : Tap → Tap → Tap → ℂ}

theorem Spanned.sum (hf : Spanned F) (i j l m w : I) :
    ‖∑ a, factors a * F (tap (modes i a) (modes j a)) (tap (modes l a) w)
      (tap w (modes m a))‖ₑ ≤
      ∫⁻ p, ∫⁻ q, ∫⁻ z, ‖∑ a, factors a * Warm.phase (modes i a) (modes j a) p *
        Warm.phase (modes l a) w q * Warm.phase w (modes m a) z *
        F (sample p) (sample q) (sample z)‖ₑ ∂ν ∂ν ∂ν := by
  refine (sum_tap factors (modes i) (modes j)
    (fun a x => F x (tap (modes l a) w) (tap w (modes m a)))
    (fun _ => hf.1 _ _)).trans (lintegral_mono fun p => ?_)
  refine (sum_tap (fun a => factors a * Warm.phase (modes i a) (modes j a) p)
    (modes l) (fun _ => w) (fun a x => F (sample p) x (tap w (modes m a)))
    (fun _ => hf.2.1 _ _)).trans (lintegral_mono fun q => ?_)
  exact sum_tap (fun a => factors a * Warm.phase (modes i a) (modes j a) p *
    Warm.phase (modes l a) w q) (fun _ => w) (modes m)
    (fun _ x => F (sample p) (sample q) x) (fun _ => hf.2.2 _ _)

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar


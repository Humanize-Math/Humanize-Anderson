import Critical.TransitArcScalarTierNumerics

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


open Ordered (tiers grow)
variable [IsProbabilityMeasure μ]

def ThirdCap (μ : Measure Ω) (V : Channels Ω) (N σ r t : ℝ) :=
  ∀ k : I,
    let W := weight (radiusTime t) k
    ‖triangle μ V 0 0 k‖ ≤ cornerCost N r t 96*W ∧
    ‖triangle μ V 0 0 k‖ ≤ 1/(Origin.root N)^148*W ∧
    ‖variation μ V 0 0 k‖ ≤ σ*cornerCost N r t 36*W

theorem third_cap (hn : Wide N) (hs : 0 ≤ σ) (hr : r ≤ t)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t) :
    ThirdCap μ V N σ r t := by
  intro k
  let g := 1/Real.sqrt N
  let T := duoScale N σ
  have he := ht.read (α:=Fin 3) (by decide) (by decide) ![0,0,k] ![0,k,0]
  have h₀ : (H)*g^3*Ordered.factor (H) g r t 3 = grow ((H)^3*g^4) ((H)*g^3) r t := by
    rw [Ordered.factor,if_pos (le_refl 3)]
    unfold grow
    ring
  have h₁ : (H)*T*g^(3-1)*Ordered.factor (H) g r t 3 =
      grow ((H)^3*(T*g^3)) ((H)*T*g^2) r t := by
    rw [Ordered.factor,if_pos (le_refl 3)]
    unfold grow
    ring
  have hm : Ordered.Improved μ (fun _ _ => V) ![0,0,k] ![0,k,0] (H) g T r 0 t := by
    simp only [Fintype.card_fin] at he
    unfold g at h₀ h₁
    unfold T at h₁
    rw [h₀,h₁] at he
    exact he
  obtain ⟨hl,hu⟩ := Ordered.third_ring 0 0 k hm
  obtain ⟨hb,hc,hv⟩ := tier_numerics hn hs hr
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw := (pos t).le
  exact ⟨shade_lift k (corner_pos hn r t 96).le (hl.trans (mul_le_mul_of_nonneg_left hb hw)),
    shade_lift k (by positivity) (hl.trans (mul_le_mul_of_nonneg_left hc hw)),
    shade_lift k (mul_nonneg hs (corner_pos hn r t 36).le)
      (hu.trans (mul_le_mul_of_nonneg_left hv hw))⟩

end Critical.Tangent.Cubic.Feed.Scalar

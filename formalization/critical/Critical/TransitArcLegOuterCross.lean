import Critical.TransitArcLegOuterPair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegOuterCrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterCrossSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


variable {D α β : ℝ} {a' : Coordinates.Kinetic}

def barrier (t : ℝ) (a : Coordinates.Kinetic) := harmonics (stripValue t a)

theorem barrier_left {hr : 0 < t/512} (hw : 0 < w) (hg : 0 < γ) (ha : 2*(2*γ) ≤ α)
    (hb : 2*γ ≤ β) (hc : edgeBound (2*γ) C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 < t) (hx : ‖a‖ ≤ 1/8)
    (hv : ∀ x y, ‖legWaves (stripValue t a) (x-y)‖ ≤ A/w^6*edge α w x y)
    (hu : StronglyMeasurable U) (hp : ∀ v, OuterCap hr (U v) w B β) :
    OuterGate hr (fun v => U v * barrier t a) w (C*A*B) γ := by
  refine ⟨hu.mul stronglyMeasurable_const,fun v => ?_⟩
  exact (hp v).right hw (by positivity) ha hb hc hA hB (stripValue_sum ht hx) hv

theorem barrier_right {hr : 0 < t/512} (hw : 0 < w) (hg : 0 < γ) (ha : 2*(2*γ) ≤ α)
    (hb : 2*γ ≤ β) (hc : edgeBound (2*γ) C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 < t) (hx : ‖a‖ ≤ 1/8)
    (hv : ∀ x y, ‖legWaves (stripValue t a) (x-y)‖ ≤ A/w^6*edge α w x y)
    (hu : StronglyMeasurable U) (hp : ∀ v, OuterCap hr (U v) w B β) :
    OuterGate hr (fun v => barrier t a * U v) w (C*A*B) γ := by
  refine ⟨stronglyMeasurable_const.mul hu,fun v => ?_⟩
  exact (hp v).left hw (by positivity) ha hb hc hA hB (stripValue_sum ht hx) hv

def switchedPair (t : ℝ) (a a' : Coordinates.Kinetic) (U V Q : Ω → Op) (v : Ω) : Op :=
  (1 + U v*(screen t a-screen t a'))*Q v*(1 + (screen t a-screen t a')*V v)

theorem across_barriers {hr : 0 < t/512} (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hb : ‖a'‖ ≤ 1/8)
    (hl : OuterGate hr (fun v => U v*barrier t a - U v*barrier t a') w B γ)
    (hv : OuterGate hr (fun v => barrier t a*V v - barrier t a'*V v) w B γ)
    (hq : StronglyMeasurable Q) (hu : Across μ hr Q x y w γ D)
    (hw : 0 < w) (hc : edgeBound γ C) (hd : 0 ≤ D) (hB : 0 ≤ B)
    (hC : 0 ≤ C) :
    EntryPrice μ hr (switchedPair t a a' U V Q) x y ((1+C*B)^2*D) := by
  have he (v : Ω) : U v*(screen t a-screen t a') =
      (U v*barrier t a-U v*barrier t a')*padded hr 1 := by
    rw [mul_sub,(stripValue_factor ht ha hr).2,(stripValue_factor ht hb hr).2,
      sub_mul,mul_assoc,mul_assoc]
    rfl
  have hf (v : Ω) : (screen t a-screen t a')*V v =
      padded hr 1*(barrier t a*V v-barrier t a'*V v) := by
    rw [sub_mul,(stripValue_factor ht ha hr).1,(stripValue_factor ht hb hr).1,
      mul_sub,mul_assoc,mul_assoc]
    rfl
  unfold switchedPair
  simp_rw [he,hf]
  exact hl.pair hv hq hu hw hc hd hB hC

end Critical.LinearFlow.Meter

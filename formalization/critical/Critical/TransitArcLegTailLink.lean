import Critical.TransitArcLegTailHeat
import Critical.TransitArcShellNorm

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcTailLinkSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcTailLinkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcTailLinkProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)



variable {α β C : ℝ}

theorem heat_link {d d₀ d₁ d₂ : ℝ} (hd : d ≤ d₀+d₁+d₂)
    (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hk : 0 < κ)
    (hα : 2*κ ≤ α) (hβ : κ ≤ β) :
    Real.exp (-β*d₁)*Real.exp (-α*d₀)*Real.exp (-α*d₂) ≤
      Real.exp (-κ*d)*Real.exp (-κ*d₀)*Real.exp (-κ*d₂) := by
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hd hk.le,mul_le_mul_of_nonneg_right hα h₀,
    mul_le_mul_of_nonneg_right hα h₂,mul_le_mul_of_nonneg_right hβ h₁]

def LocalHeat (u : E₀) (x : UnitTorus) (b : Seed.Cover w) (α B : ℝ) : Prop :=
  ∀ i, ‖slice b i u‖ ≤ B*Real.exp (-α*(dist x (b.center i)/w))

theorem heat_link_pair (h : SpatialPair M w β A)
    (hw : 0 < w) (hk : 0 < κ) (hα : 2*κ ≤ α) (hβ : κ ≤ β) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : LocalHeat u x b α B) (hg : LocalHeat v y b α C)
    (i j : Fin b.n) :
    ‖⟪M (slice b i u),slice b j v⟫_ℂ‖ ≤
      A*B*C*Real.exp (-κ*(dist x y/w))*
        Real.exp (-κ*(dist x (b.center i)/w))*Real.exp (-κ*(dist y (b.center j)/w)) := by
  let a := b.center i
  let e := b.center j
  have ht : dist x y/w ≤ dist x a/w+dist a e/w+dist y e/w := by
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [dist_triangle x a y,dist_triangle a e y,dist_comm e y]) hw.le
  have hp := heat_link ht (by positivity) (by positivity) (by positivity) hk hα hβ
  refine (h (slice_inside b i u) (slice_inside b j v)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf i) (by positivity))
    (hg j) (norm_nonneg _) (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ A*B*C by positivity)
  unfold a e at hh
  convert hh using 1 <;> ring

end Critical.LinearFlow.Meter

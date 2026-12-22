import PaperAlignment.ShapeChordFirstApplied
import PaperAlignment.ShapeChordReduction
import PaperAlignment.ShapeChordFirstNoise

/-! Initial entry for the physical shape sensor, conditional on one
centered Taylor coefficient and the homogeneous covariance columns. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordFirstEntryOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
open Gauge.Shot (allowance)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open TwoLoop.Return.Difference Tangent.Radii
variable {τ : ℝ} (f : Fit N A τ) (hu : β ≤ 1/100000000)
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "stage" => (F.pinned r₀)


open Tangent.Origin


theorem first_entry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ K in atTop, ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    CovarianceColumns T g →
    (∀ a, |a| ≤ root N^(-79:ℤ) → T.m 0 (1,a,0,0) = 0 →
      |T.b 0 (1,a,0,0)| ≤ K/4*(g^2)^2) →
    Match.ShapeSolve.Entry T (Real.exp A) (K*(g^2)^2) (K/200*g^2) := by
  obtain ⟨C,hC,hc⟩ := first_box W φ ψ m B J hu
  filter_upwards [eventually_ge_atTop C] with K hk
  have hK := hC.trans_le hk
  filter_upwards [hc K hk,first_scalar W φ ψ m B J hu,segment_first_mass W φ ψ m B J hu,
    eventually_ge_atTop (640000:ℝ),eventually_ge_atTop (64*K)] with N hz hs h₁ hN hn
  intro A τ F r₀ w hw f U hp hq σ j h g T ha hv hb he
  let e' : Gauge.Bounds := ⟨0,0,0⟩
  have hg : 0 < g := h.data.g_positive.trans_eq (values h.pos w.2.1 h.inside).2.1
  have hu' : g ≤ 1/100 := by
    change g^2*N ≤ 64 at hq
    nlinarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg g),hq]
  have hv' : (ν₀).real (h.safe j)ᶜ ≤ 1/100 := by
    refine hv.trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp A,f.low,hN])
  have ht : K*g^2 ≤ 1 := by
    change g^2*N ≤ 64 at hq
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg g),hq]
  obtain ⟨hm₀,hm₁,hm₂⟩ := h₁ r₀ (F.pinned r₀) hw f hp hq ha hv' e'
  refine reduce_shape_entry T hg hu' hK (by linarith only : 4*(K/4) ≤ K) ht ?_ ?_ ?_
    hb.1 hb.2.1 hb.2.2 (hs hw f U hp hq ha hv') (hz hw f U hp hq ha hv) he
  · unfold T
    rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,1,0,0) rfl]
    exact hm₀
  · unfold T
    rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,0,g,0) rfl]
    exact hm₁
  · intro H
    unfold T
    rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,0,0,H) rfl]
    exact hm₂ H

end ShapeGauges
end Critical.Shield.Method.Vary
end
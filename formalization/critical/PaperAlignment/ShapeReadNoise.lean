import PaperAlignment.ShapeReadColumns
import PaperAlignment.ShapeChordFirstEntry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segChordFirstNoise : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem segment_first_noise (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    CovarianceColumns T g := by
  filter_upwards [segment_first_columns W φ ψ m hprof B J hu,
    segment_matrix_covariance_column W φ ψ m hprof B J hu]
    with N hc hd
  intro A τ F r₀ w hw f U hp hq σ j h g T ha hE
  let e' : Gauge.Bounds := ⟨0,0,0⟩
  have hg : 0 < g := h.data.g_positive.trans_eq (values h.pos w.2.1 h.inside).2.1
  obtain ⟨h₁,h₂⟩ := hc r₀.property hw f hp hg hq ha hE e'
  have h₃ := hd r₀.property hw f hp hg hq ha hE e'
  unfold CovarianceColumns T
  refine ⟨?_,?_,?_⟩
  · rw [same_variance hw f hu U e' 0 (0,1,0,0) rfl]
    exact h₁
  · rw [same_variance hw f hu U e' 0 (0,0,g,0) rfl]
    exact h₂
  · intro H
    rw [same_variance hw f hu U e' 0 (0,0,0,H) rfl]
    exact h₃ H

theorem segment_partials (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    CovarianceColumns T g ∧ ∀ C ≥ (24:ℝ), Match.Partials (T.m 0) (T.b 0) C g (1/20) := by
  filter_upwards [segment_first_noise W φ ψ m hprof B J hu,segment_first_mass W φ ψ m B J hu,
    eventually_ge_atTop (1:ℝ)] with N hc hd hN
  intro A τ F r₀ w hw f U hp hq σ j h g T ha hE
  let e' : Gauge.Bounds := ⟨0,0,0⟩
  have hv : (ν₀).real (h.safe j)ᶜ ≤ 1/100 := by
    refine hE.trans ?_
    rw [show -(100:ℝ)*A = -(100*A) by ring,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (100*A),f.low,hN])
  obtain ⟨hm₀,hm₁,hm₂⟩ := hd r₀ (F.pinned r₀) hw f hp hq ha hv e'
  have hn := hc hw f U hp hq ha hE
  refine ⟨hn,?_⟩
  intro C hC
  refine ⟨?_,?_,?_,hn.1.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)),hn.2.1,?_⟩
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
  · intro H
    exact (hn.2.2 H).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hC])) (norm_nonneg _))

end ShapeGauges
end Critical.Shield.Method.Vary
end

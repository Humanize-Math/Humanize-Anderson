import PaperAlignment.ShapeChordFirstKinetic
import PaperAlignment.ShapeChordMeanBound
import PaperAlignment.ShapeChordUniformPivot
import PaperAlignment.ShapeChordUniformMatrix
import PaperAlignment.ShapeChordRect

/-! Actual centered mixed directions in the full initial kinetic box. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordFirstAppliedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem first_box (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ C : ℝ, 0 < C ∧ ∀ K ≥ C, ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ∀ a b H, |b| ≤ K*(g^2)^2 → ‖H‖ ≤ K/200*g^2 → T.m 0 (1,a,b,H) = 0 →
      |a| ≤ root N^(-79:ℤ) ∧ ‖T.z 0 (1,a,b,H)-H‖ ≤ K/200*g^2/2 := by
  obtain ⟨C,hC,hc⟩ := first_kinetic W φ ψ m B J hu
  refine ⟨1000*(C+4),by positivity,?_⟩
  intro K hk
  have hK : 0 ≤ K := (by positivity : 0 ≤ 1000*(C+4)).trans hk
  filter_upwards [hc,first_mean W φ ψ m B J hu,segment_first_mass W φ ψ m B J hu,
    segment_noise_column W φ ψ m B J q.beta hu,
    segment_matrix_column W φ ψ m B J q.beta hu,
    segment_scalar_small W φ ψ m B J hu,
    grows.eventually (eventually_ge_atTop (100:ℝ)),
    grows.eventually (eventually_ge_atTop K),eventually_ge_atTop (640000:ℝ)]
    with N hz hm h₁ hn hM hs hx hL hN
  intro A τ F r₀ w hw f U hp hq σ j h g T ha hv a b H hb hH he
  let e' : Gauge.Bounds := ⟨0,0,0⟩
  have hg : 0 < g := h.data.g_positive.trans_eq (values h.pos w.2.1 h.inside).2.1
  have hu' : g ≤ 1/100 := by
    change g^2*N ≤ 64 at hq
    nlinarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg g),hq]
  have hv' : (ν₀).real (h.safe j)ᶜ ≤ 1/100 := by
    refine hv.trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp A,f.low,hN])
  have hg' : g^2*root N^100 ≤ 64 := by rw [hundred (zero_lt_one.trans f.positive)]; exact hq
  obtain ⟨hm₀,hm₁,hm₂⟩ := h₁ r₀ (F.pinned r₀) hw f hp hq ha hv' e'
  have ha' : |a| ≤ root N^(-79:ℤ) := by
    refine box_center (T.m 0) hx hg hu' hK hL hg' hb hH ?_ ?_ ?_ (hm hw f U hp ha) he
    · unfold T
      rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,1,0,0) rfl]
      exact hm₀
    · unfold T
      rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,0,g,0) rfl]
      exact hm₁
    · unfold T
      rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,0,0,H) rfl]
      exact hm₂ H
  have hr := first_kinetic_error (by linarith only [hx] : 1 ≤ root N) (inverse_strength hp f hg)
  refine ⟨ha',box_kinetic (T.z 0) hx hg hu' hK hk hr ha' hb hH ?_ ?_ ?_ (hz hw f U hp hq ha hv)⟩
  · unfold T
    rw [same_matrix hw f hu U e' 0 (0,1,0,0) rfl]
    exact hs (u₀:=r₀) (F.pinned r₀) hw f hp hq ha e'
  · unfold T
    rw [same_matrix hw f hu U e' 0 (0,0,g,0) rfl]
    exact hn (u₀:=r₀) (F.pinned r₀) hw f hp hq ha e'
  · unfold T
    rw [same_matrix hw f hu U e' 0 (0,0,0,H) rfl]
    exact hM (u₀:=r₀) (F.pinned r₀) hw f hp hq ha hv' e' H

end ShapeGauges
end Critical.Shield.Method.Vary
end
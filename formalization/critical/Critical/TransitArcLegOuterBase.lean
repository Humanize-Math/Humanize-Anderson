import Critical.TransitArcLegOuterCap
import Critical.TransitArcLegTailCap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegOuterBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterBaseSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


variable {D α β : ℝ} {a' : Coordinates.Kinetic}


open Modes
variable {δ : ℝ}

theorem OuterCap.mono {M : Op} (h : OuterCap hr M w B β) (hw : 0 < w)
    (hb : 0 ≤ B) (hbc : B ≤ C) (hγ : γ ≤ β) : OuterCap hr M w C γ := by
  intro x y
  refine (h x y).trans ?_
  exact mul_le_mul (div_le_div_of_nonneg_right hbc (sq_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (by positivity)))
    (Real.exp_pos _).le (div_nonneg (hb.trans hbc) (sq_nonneg _))

structure OuterBase (δ B D β : ℝ) : Prop where
  pos : 0 ≤ D
  decay : 0 < β
  sample : ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
    ∀ {Z : Type} [MeasurableSpace Z] {G₀ : KineticMatrix}
    (hG : matrixCube G₀ (1/8)) {d : Modes.Sample Z} {a : Coordinates.Kinetic}
    (z : Z) (hr : 0 < t/512), d.ref.D = (matrixKinetic G₀ hG).D →
    Decay.Prepared (d.V z) w B → Secure d t a (t/δ) →
    OuterCap hr (reaction d t a z) w D β
  free : ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
    ∀ (ht : 0 < t) (hr : 0 < t/512) {x a : Coordinates.Kinetic}
    (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8), ‖x‖ ≤ 1/32 →
    OuterCap hr (switchedGreen ht hx ha) w D β

theorem outer_base (hd : 0 < δ) (hb : 0 ≤ B) : ∃ D β, OuterBase δ B D β := by
  obtain ⟨C,α,hc,hα,h⟩ := replay_rapid hd hb
  obtain ⟨D,β,hd',hβ,h'⟩ := short_rates Unit
  obtain ⟨U,u,hu,hu',hm⟩ := rapid_kernel hα
  obtain ⟨V,v,hv,hv',hn⟩ := rapid_kernel hβ
  refine ⟨U*C+V*D,min u v,by positivity,lt_min hu' hv',?_,?_⟩
  · intro w t hw h₀ hπ ht Z _ G₀ hG d a z hr hD hV h₁
    subst t
    have hg : OuterCap hr (reaction d (w^2) a z) w (U*C) u :=
      hm hw h₀ rfl hr (h hw h₀ hπ le_rfl hG z hD (fun {_ _} hf => hV hf) h₁) hc
    exact hg.mono hw (by positivity) (le_add_of_nonneg_right (by positivity)) (min_le_left u v)
  intro w t hw h₀ hπ ht h₁ hr x a hx ha hs
  subst t
  have he := h' hw h₀ hπ h₁ le_rfl
  have hg : OuterCap hr (switchedGreen h₁ hx ha) w (V*D) v :=
    hn hw h₀ rfl hr (blank_rapid he hx hs ha) hd'
  exact hg.mono hw (by positivity) (le_add_of_nonneg_left (by positivity)) (min_le_right u v)

end Critical.LinearFlow.Meter

import Critical.SpatialFourthSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthObservedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {θ ε : ℝ}

theorem observed_panels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {J ε : ℝ} {rates : Contact.Rates}, 0 < ε →
        Spatial.ScarceAt W φ m 2 B J (rates.height φ β J) →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (v : Gauge W φ m B (-w.1)) {k : ℕ} (hk : k ≤ s.grid.k), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) →
          (∀ j < k, ObservedRecord W φ q m 2 B J rates (v.lockedSample w.2.1) j) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-6*A) ∧
            ∀ z ∉ E, ∀ j, ∀ hj : j < k,
              h.Panel (hj.trans_le hk) z (-w.1) (Real.exp (ε*(-w.1))) (Real.exp (-θ*A)) := by
  obtain ⟨L,hL⟩ := probe_panels W φ q B hb K hθ
  refine ⟨L,?_⟩
  intro m hm hp hf J ε rates hε hc
  obtain ⟨U,hU,hu⟩ := hL hm hp hf
  filter_upwards [hu,prefix_panels hc hε hU] with A ha ha' s w h v k hk hl he ht hr
  refine ha' h hk (Real.exp_pos _).le hl (fun _ hj => ha h hj) ?_
  intro j hj
  exact h.prefix_of_observed v hl he (hj.trans_le hk)
    ((s.grid.logPoint_mono hj).trans_lt ht) (hr j hj)

end Room
end Gauge
end Critical.Shield.Method.Vary

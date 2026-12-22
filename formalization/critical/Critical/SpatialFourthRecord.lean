import Critical.SpatialFourthTape
import Critical.SpatialFourthSmall

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthRecordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L Y a₀ θ ε : ℝ}

/-- The known estimates needed for the law of a frozen face, compared with
the unconditioned record. The test itself does not occur in these conditions. -/
def PrefixAt (h : s.Room w) (j : ℕ) (L J Y M : ℝ) :=
  ∃ (a : Course (Space Ω) m) (t : ℝ),
    a.i.length = M ∧ (a.pre j) = h.frozenStage j ∧
    a.τ = s.startTime ∧ Real.exp t^2 = s.grid.t (j+1) ∧
    AdmissibleRecord W φ q m L B J a ∧ Face a t j ∧
    priorSafe a P j ∧ nearCap a P (Y*a.i.variance) (coupling a.i.strength a.i.ε) j t

theorem panel_record (hc : Spatial.ScarceAt W φ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {F : ℝ}, 0 ≤ F → 1 ≤ (⌊A⌋₊:ℝ) → (⌊A⌋₊:ℝ) ≤ M →
      h.ProbePanel hj U F → h.PrefixAt j L J Y M →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, h.Panel hj z M (Real.exp (ε*M)) F := by
  filter_upwards [hc.joint_resolved hU hε] with M hm
  intro A s w h j hj F hF h₁ hn hp he
  obtain ⟨a,t,hM,he,hτ,ht,ha,hf,hs,hn'⟩ := he
  obtain ⟨E,hE,hu,hv⟩ := hm hM ha hf hs hn'
  obtain ⟨E',hE',hu',hv'⟩ := h.layer_fibres j hE
  refine ⟨E',hE',hu'.trans hu,?_⟩
  intro z hz
  obtain ⟨u,hu,hu'⟩ := hv' z hz
  have hh := hv u hu (Frozen.cube (mul_pos (by norm_num : (0:ℝ)<10) q.setup.pos)
    q.setup.small) (h.selected hj z)
  rw [hτ,ht,he,hu'] at hh
  have hh' := hh (Frozen.Reference.inverse h hj z h.frozen_above)
  refine ⟨hn,h₁,hF,?_⟩
  intro x l
  obtain ⟨hw,hq,hw',e,r,he',hr,hr',hh'',hx,hb⟩ := hp z x l
  exact ⟨e,r,⟨he',hr,hr',hh'',hx,hh' _ hw' hw hq⟩,hb⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

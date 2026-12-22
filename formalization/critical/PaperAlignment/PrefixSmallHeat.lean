import Critical.AnnulusPowerBase
import PaperAlignment.PowerMicroEndColumns

/-! Local forms of the sixteenth-power and column estimates, with cap
only through the observed radius on either closed arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixSixteenBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

theorem prefix_arc16 (hc : Spatial.Deep.Sixteen ζ₀ W φ m 2 B J T)
    (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ -β*A → AdmissibleRecord W φ q m 2 B J (s.sample x) →
      Inward (s.sample x) P R T → Through (s.sample x) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*A)) ∧
        ∀ z ∉ E, PowerArc16 (h.contact hj ht) z (A^η) C := by
  let D := max C (C/β)
  have hc' : 0 < D := hC.trans_le (le_max_left _ _)
  filter_upwards [hc hc' hη] with A hm s x h j R t hj ht _ ha hi hp
  have hf : Face (s.sample x) t j := by
    rw [← s.rolling_at_base x]
    exact ⟨hj,ht⟩
  have hu : (s.sample x).pre j = h.stage j := by
    have hg (M : ℝ) (hp : 0 < M) (he : M = A) :
        (s.sample x).pre j = (s.fixedCourse hp x).pre j := by
      subst M
      rw [s.fixed_at_base]
    exact hg _ h.pos (neg_neg A)
  have hs := hp.near (by linarith only [hi.large]) hi.gap hf
  have hm' : (s.sample x).i.length = A := record_length s.pos x
  obtain ⟨E,hE,hp',hv⟩ := hm hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz f h₀
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  let y := h.contact hj ht
  have hi' := hv u hu₀ h.cube (y.G z)
  rw [hu,he',← h.true_arc_time hj ht] at hi'
  have hg : ‖y.G z f‖ ≤ y.S*D :=
    ((y.G z).le_opNorm f).trans ((mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg f)).trans
      ((mul_le_mul_of_nonneg_left h₀ (div_pos y.positive q.beta).le).trans (by
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) y.positive.le)))
  rw [show (h.contact hj ht).S^2 = Real.exp t^4 by rw [h.true_arc_time hj ht];ring]
  refine hi' ?_ f hg (h₀.trans (le_max_left _ _))
  · rw [h.true_arc_time hj ht]
    exact h.true_inverse hj ht z

end Room
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {T : ℝ} {ζ₀ : Spatial.Deep.Depth}
theorem prefix_columnsRatio (hc : Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J T) (hb : β ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0))
      {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ -β*A → AdmissibleRecord W φ q m 2 B J (s.sample x) →
      Inward (s.sample x) P R T → Through (s.sample x) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*A)) ∧
        ∀ z ∉ E, ColumnTestRatio (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨D,hD,hh⟩ := hc.local_columnsRatio hb
  refine ⟨D,hD,?_⟩
  filter_upwards [hh] with A hm s x h j R t hj ht _ ha hi hp
  have hf : Face (s.sample x) t j := by
    rw [← h.pulse_sample]
    exact ⟨hj,ht⟩
  have hu : (s.sample x).pre j = h.stage j := by
    rw [← h.pulse_sample]
    rfl
  have hτ : (s.sample x).τ = s.startTime := by
    rw [← h.pulse_sample]
    rfl
  have hs := hp.near (by linarith only [hi.large]) hi.gap hf
  have hm' := s.at_length x
  obtain ⟨E,hE,hp',hv⟩ := hm hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  have he'' : (h.contact hj ht).b.A z = ((s.sample x).pre j).A u := by
    rw [hu,he']
    rfl
  rw [← hτ]
  intro F hF ha y r Q ρ hp hr
  exact hv u hu₀ h.cube (h.contact hj ht) z rfl (h.true_arc_time hj ht) he'' hF ha hp hr

end Critical.Shield.Method.Vary.Gauge.Room
end

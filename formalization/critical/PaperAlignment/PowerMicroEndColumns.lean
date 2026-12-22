import PaperAlignment.PowerMicroPulse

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
theorem terminal_columnsRatio (hc : Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J T) (hb : β ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0))
      {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ -β*A → AdmissibleRecord W φ q m 2 B J (s.sample x) →
      Inward (s.sample x) P R T → Through (s.sample x) P (-β*A) R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*A)) ∧
        ∀ z ∉ E, ColumnTestRatio (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨D,hD,hh⟩ := hc.local_columnsRatio hb
  refine ⟨D,hD,?_⟩
  filter_upwards [hh] with A hm s x h j R t hj ht hy ha hi hp
  have hf : Face (s.sample x) t j := by
    rw [← h.pulse_sample]
    exact ⟨hj,ht⟩
  have hu : (s.sample x).pre j = h.stage j := by
    rw [← h.pulse_sample]
    rfl
  have hτ : (s.sample x).τ = s.startTime := by
    rw [← h.pulse_sample]
    rfl
  have hpre : Through (s.sample x) P t R :=
    fun k hk t' ht' hu => hp k hk t' ht' (hu.trans hy)
  have hs := hpre.near (by linarith only [hi.large]) hi.gap hf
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

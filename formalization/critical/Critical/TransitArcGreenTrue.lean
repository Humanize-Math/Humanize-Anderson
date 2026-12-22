import Critical.SpatialTotalTrue
import Critical.TransitArcGreenScarce
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenTrueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ColumnTest (b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (τ r D : ℝ) : Prop :=
  ∀ {F : ℝ}, 1 ≤ F → τ ≤ (r/F^8)^2 →
    ∀ {y : UnitTorus} {R : ℝ} {Q : UnitTorusOperator} {ρ : Critical.Collar.Radius},
      Critical.Collar.Plateau Q ρ (Metric.ball y R) → R ≤ r/F^8 →
      Board.Green.ColumnPrice b Q z F D

theorem true_columns (hc : Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J T) (hb : β ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (v : Gauge W φ m B (-w.1)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
      AdmissibleRecord W φ q m 2 B J (v.sample w.2.1) →
      Inward (v.sample w.2.1) P R T → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ColumnTest (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨D,hD,hh⟩ := hc.local_columns hb
  refine ⟨D,hD,?_⟩
  filter_upwards [hh] with M hm A s w h v j R t hj ht hM hl he hy ha hi hp
  obtain ⟨hf,hu,hτ⟩ := h.matched_physical v hl he hj ht hy
  have hs := ((s.through v w.2.1 hl he hy).mp hp).near
    (by linarith only [hi.large]) hi.gap hf
  have hm' : (v.sample w.2.1).i.length = M := (record_length v.pos w.2.1).trans hM
  obtain ⟨E,hE,hp',hv⟩ := hm hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  have he'' : (h.contact hj ht).b.A z = ((v.sample w.2.1).pre j).A u := by
    rw [hu,he']
    rfl
  rw [← hτ]
  intro F hF ha y r Q ρ hp hr
  exact hv u hu₀ h.cube (h.contact hj ht) z rfl (h.true_arc_time hj ht) he'' hF ha hp hr

end Room
end Gauge
end Critical.Shield.Method.Vary

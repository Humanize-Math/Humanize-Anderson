import Critical.TransitArcGreenTrue

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPhysicalColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem physical_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        (_v : Gauge W φ m B (-w.1)) {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
        Trajectory.Body.Safe β J (-w.1) w.2.1 →
        Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*(-w.1))) ∧
          ∀ z ∉ E, ColumnTest (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨l,hsc,hin⟩ := ((Spatial.Deep.all_scarce W φ m 2 (by norm_num) hf hh hb hc hδ hu hT).and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨D,hD,h⟩ := true_columns (hsc J) (by linarith only [hu])
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and h)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop M] with A ha s w h v j t hj ht hl he hy hv hp
  obtain ⟨h₁,h₂⟩ := hd _ (ha.trans hl)
  have hv := v.valid hv
  have hi := h₁ _ (record_length v.pos w.2.1) hv
  exact h₂ h v hj ht rfl hl he hy hv hi hp

end Room
end Gauge
end Critical.Shield.Method.Vary

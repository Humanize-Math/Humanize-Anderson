import Critical.TangentSlotNearArc

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearLawVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}




variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {μ : Measure Z} {ν : Measure Y} {p : ℕ} {D : ℝ} {S : Set Z} {Q : Set Y}
    {f : Y → Z} {E : Type} [NormedAddCommGroup E] {V : Z → E}

theorem restrict_law (hf : MeasurePreserving f ν μ) (hs : MeasurableSet S) :
    MeasurePreserving f (ν.restrict (f ⁻¹' S)) (μ.restrict S) :=
  ⟨hf.measurable,by rw [← Measure.restrict_map hf.measurable hs,hf.map_eq]⟩

theorem cap_marginal (hf : MeasurePreserving f ν μ) (hs : MeasurableSet S) (ht : Q ⊆ f ⁻¹' S)
    (hV : Capped (μ.restrict S) p V D) :
    Capped (ν.restrict Q) p (fun y => V (f y)) D := by
  obtain ⟨U,hU,hu⟩ := hV
  have hh := restrict_law hf hs
  have hv : ν.restrict Q ≤ ν.restrict (f ⁻¹' S) := Measure.restrict_mono ht le_rfl
  exact ⟨_,(hU.lift _ hh).mono_measure hv,ae_mono hv (hh.quasiMeasurePreserving.ae hu)⟩

theorem measurable_marginal (hf : MeasurePreserving f ν μ) (hs : MeasurableSet S)
    (ht : Q ⊆ f ⁻¹' S) (hV : AEStronglyMeasurable V (μ.restrict S)) :
    AEStronglyMeasurable (fun y => V (f y)) (ν.restrict Q) :=
  (hV.comp_quasiMeasurePreserving (restrict_law hf hs).quasiMeasurePreserving).mono_measure
    (Measure.restrict_mono ht le_rfl)

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal


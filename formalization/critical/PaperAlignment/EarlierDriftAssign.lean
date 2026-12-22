import PaperAlignment.EarlierPanelDecay
import PaperAlignment.EarlierPanelRow
import PaperAlignment.EarlierLinearLocality

/-! Weighted measured version of the paired difference at a scheduled boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


local notation "UV" => UnitTorusL2
variable {X : TangentV} {r κ : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "σ₀" => scaling w A (r₀) X

attribute [local fun_prop] continuous_physicalHeatVector

theorem earlier_drift_assign (hi : i ≤ endIndex) (X : TangentV)
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀) :
    let b := d.site hi
    let T := d.current hi hi X
    let S := (h₀).safe (ind i)
    ∃ V : PT → ((ℕ → Ω) × (ℕ → Ω)) → ℝ, Measurable (Function.uncurry V) ∧
      ∀ᵐ z ∂μ.restrict (S ×ˢ S), ∀ p : PT,
        V p z = ‖Reading.report b.positive (T z.1 - T z.2) p‖ / (scaling w A (r₀) X) := by
  intro b T S
  let a := s.scheduled d.fit d.small hi
  have hm : AEStronglyMeasurable T ((ν₀).restrict S) := by
    have hh := d.running_measured hi X a.bound a.arc
    rw [funext (d.runningRow_block hi X a)] at hh
    exact hh
  let T' := hm.mk T
  have ht : StronglyMeasurable T' := hm.stronglyMeasurable_mk
  let F (z : PT × Op) := ‖Reading.report b.positive z.2 z.1‖ / (scaling w A (r₀) X)
  have hc : Continuous F := by
    unfold F Reading.report physicalHeatSmoothedKernel
    fun_prop
  refine ⟨fun p v => F (p,T' v.1-T' v.2),?_,?_⟩
  · have hh : StronglyMeasurable (fun z : PT × ((ℕ → Ω) × (ℕ → Ω)) =>
        (z.1,T' z.2.1-T' z.2.2)) :=
      measurable_fst.stronglyMeasurable.prodMk ((ht.comp_measurable
        (measurable_fst.comp measurable_snd)).sub (ht.comp_measurable
          (measurable_snd.comp measurable_snd)))
    exact (hc.comp_stronglyMeasurable hh).measurable
  have hs : MeasurableSet S := (h₀).safe_meas a.bound
  have hv := (ae_restrict_iff' hs).mp hm.ae_eq_mk
  filter_upwards [ae_restrict_mem (hs.prod hs),
    ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hv),
    ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae hv)] with z hz h₁' h₂' p
  unfold F T'
  rw [← h₁' hz.1,← h₂' hz.2]

theorem earlier_drift_row (hi : i ≤ endIndex) (X : TangentV)
    (z z' : ℕ → Ω) (u : PT) :
    let a := s.scheduled d.fit d.small hi
    Reading.report (d.site hi).positive (d.current hi hi X z - d.current hi hi X z') u =
      d.rowEntry hi X a.bound a.arc u z - d.rowEntry hi X a.bound a.arc u z' := by
  intro a
  simp_rw [d.rowEntry_block hi X a u]
  change _ = Reading.report (d.site hi).positive (d.current hi hi X z) u -
    Reading.report (d.site hi).positive (d.current hi hi X z') u
  unfold Reading.report physicalHeatSmoothedKernel
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]

end Board
end Gauge
end Critical.Shield.Method.Vary
import Critical.AnnulusAccept
import Critical.AnnulusAverage
import Critical.AnnulusSupported

/-! No direct contribution is made once the chosen Gaussian directions stop.
The variational field still propagates through all later masks. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}

theorem inactive_offsets (e : Offsets W (h.channels j) b ρ A)
    (v : Input) (hw : ∀ᶠ u in 𝓝 w, s.Room u) {i : ℕ} (hj : j ≤ s.grid.k)
    (he : ∀ l ∈ Finset.Ico i j, e.Inactive (l+1)) :
    Gauge.Shot.Propagates h v (h.jointResponse (coord (j+1)) b ρ) i j :=
  h.propagates _ _ _ _ hw hj (fun l hl => (he l hl).average)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem evaluate_joint {Z H : Type} [MeasurableSpace Z] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [SecondCountableTopology H] (D : Z → H →L[ℝ] Operator)
    (hd : ∀ u x, Measurable (fun z => D z u x)) {U : Z → H}
    (hm : StronglyMeasurable U) (x : UnitTorusL2) : Measurable (fun z => D z (U z) x) := by
  letI : MeasurableSpace H := borel _
  letI : BorelSpace H := ⟨rfl⟩
  have ht : Measurable (Function.uncurry (fun u z => D z u x)) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ fun u => hd u x
    intro z
    exact (D z).continuous.clm_apply continuous_const
  exact ht.comp (hm.measurable.prodMk measurable_id)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem field_version {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [SecondCountableTopology H] (π : ℕ → H →L[ℝ] RealTorusL2)
    (hj : j ≤ s.grid.k) {U : (ℕ → Ω) → H} (hm : AEStronglyMeasurable U ν₀) :
    ∃ V : (ℕ → Ω) → Operator, (∀ x, Measurable (fun z => V z x)) ∧
      ∀ᵐ z ∂ν₀, V z = h.jointRate π j z (U z) := by
  let D := (h.jointInput π hj).rate
  refine ⟨fun z => D z (hm.mk U z),?_,?_⟩
  · exact evaluate_joint D (fun u x => ((h.jointInput π hj).measured_rate u x).measurable)
      hm.stronglyMeasurable_mk
  · filter_upwards [hm.ae_eq_mk] with z hz
    rw [jointRate,dif_pos hj,hz]

theorem response_measured (e : Offsets W (h.channels j) b ρ A) {l : ℕ} (hl : l ≤ s.grid.k) :
    AEStronglyMeasurable (fun z => ‖h.jointResponse (coord (j+1)) b ρ l z‖) ν₀ := by
  have hm : AEStronglyMeasurable (b.average ρ) ν₀ := e.measured.integral_prod_right'
  obtain ⟨V,hV,he⟩ := h.field_version (coord (j+1)) hl hm
  exact (RandomPrincipal.measurable_norm V hV).aestronglyMeasurable.congr
    (he.mono fun _ hz => congrArg norm hz)

end Room
end Gauge
end Critical.Shield.Method.Vary


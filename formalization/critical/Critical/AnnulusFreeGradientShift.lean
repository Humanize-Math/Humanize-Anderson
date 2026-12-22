import Critical.AnnulusFreeMovedTape
import Critical.AnnulusFreeGlideTape
import Critical.AnnulusSequence

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance whirlDeckGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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



open Tangent.FreeSum

variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Channel
local instance whirlDeckGradientMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance whirlDeckGradientBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (κ : ℕ → H →L[ℝ] RealTorusL2)

theorem moved_inputs (j : ℕ) {u v : H}
    (huv : ∀ i, κ i v = shiftNoise x (κ i u)) :
    Travels x (h.combined κ j u) (h.combined κ j v) :=
  fun i y => Travels.lifted (h.channels j i) (huv i) y

/-- On a translated pair the actual a.e. derivative of the stochastic
potential commutes with the spatial shift. The argument lifts a common
sequence of Gaussian chords and needs no smoothness of the clipping map. -/
theorem moved_rate (hm : MovingProbes m) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂π.law, ∀ u v : H, (∀ i, κ i v = shiftNoise x (κ i u)) →
      ∀ f : UnitTorusL2, h.jointRate κ j z.2 v (torusTranslationIsometry x f) =
        torusTranslationIsometry x (h.jointRate κ j z.1 u f) := by
  haveI : IsProbabilityMeasure π.law := ⟨by
    have hu := measure_univ (μ := ν₀)
    rw [← π.left.map_eq,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at hu
    exact hu⟩
  let F : ((ℕ → Ω) × (ℕ → Ω)) → h.Tape j := h.tape j ∘ Prod.fst
  have hf : Measurable F := (h.measured_tape j).comp measurable_fst
  have hr : Rich (π.law.map F) := by
    unfold F
    rw [← Measure.map_map (h.measured_tape j) measurable_fst,π.left.map_eq]
    exact h.shifts_tape j
  have he : ∀ᵐ z ∂π.law, h.Observed κ hj z.1 ∧ h.Observed κ hj z.2 ∧
      h.MovedTape x z.1 z.2 ∧ Travels x (h.tape j z.1) (h.tape j z.2) :=
    (π.left.quasiMeasurePreserving.ae (h.observed κ hj)).and
      ((π.right.quasiMeasurePreserving.ae (h.observed κ hj)).and
        ((h.moved_data π).and (Travels.recorded π (h.channels j))))
  filter_upwards [he] with z hz
  intro u v huv f
  obtain ⟨t,a,ht,ha,hu⟩ := restricted_path hr hf he (h.tape j z.1) (h.combined κ j u)
  have hv := Travels.chord (k := fun n => h.tape j (a n).2)
    hu (fun n => (ha n).2.2.2) hz.2.2.2 (h.moved_inputs κ j huv)
  have h₁ := h.leg (a := fun n => (a n).1) (d := u) hj hz.1 (fun n => (ha n).1) ht hu
  have h₂ := h.leg (a := fun n => (a n).2) (d := v) hj hz.2.1 (fun n => (ha n).2.1) ht hv
  apply ext_inner_right ℂ
  intro g
  let T := torusTranslationIsometry x
  obtain ⟨g,rfl⟩ := T.surjective g
  rw [T.inner_map_map]
  refine tendsto_nhds_unique ((h₂.slope (T f) (T g)).congr fun n => ?_) (h₁.slope f g)
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,T]
  rw [hz.2.2.1.potential hm,(ha n).2.2.1.potential hm]
  rw [← Complex.coe_smul,← Complex.coe_smul,← map_sub,← map_smul]
  exact T.inner_map_map _ _

end Room
end Gauge
end Critical.Shield.Method.Vary

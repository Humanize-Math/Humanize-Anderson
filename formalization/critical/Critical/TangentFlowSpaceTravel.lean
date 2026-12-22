import Critical.TangentFlowSpaceReplay
import Critical.TangentFlowWarmShot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spaceTravelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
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
local instance spaceTravelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spaceTravelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


open LinearFlow.Meter Lens.Annular

namespace RawMotion

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

/-- All faces of the same slab, including both values at an insertion, use the
    response of the Gaussian motion chosen on the first face. -/
theorem travel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I),
        ∀ {l : ℕ}, j ≤ l → ∀ (hl : l ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc l),
          ∃ b : Shot.MotionData s (d.response l),
            b.Transports (h.contact hl hy).G ∧ b.Transports (h.contact hl hy).fixedG := by
  filter_upwards [eventually_ge_atTop (1:ℝ),coord_small (W:=W) (B:=B) φ m] with A ha hg
  intro s w j h he Γ I _ d l hj hl y hy
  obtain ⟨r⟩ := d.swirls_after ha hj
  let c := h.contact hl hy
  have hh := hg h he (j+1) l hl
  change ∃ b : Shot.MotionData s (h.jointResponse (coord (j+1)) d.perturb (d.offset : Measure Γ) l),
    b.Transports c.G ∧ b.Transports c.fixedG
  rw [← r.response hl hh]
  let b := r.actual hl hh
  have hs : c.S ≤ 1 := h.observation_time hl hy
  have hb := q.beta
  have e : s.potentialAt l w = c.b.V := funext (h.potential l)
  have hv : StronglyMeasurable (s.potentialAt l w) := s.potential_meas l w
  refine ⟨b.motion,?_,?_⟩
  · have hc : Elliptic (s.potentialAt l w) c.G (c.S/β) := e.symm ▸ model c
    refine b.charge hv hc (div_nonneg c.positive.le hb.le) ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hb,one_mul]
    exact (mul_le_of_le_one_left (half_pos hb).le hs).trans (half_le_self hb.le)
  · have hc : Elliptic (s.potentialAt l w) c.fixedG (c.S/(β/2)) :=
      e.symm ▸ Lens.Annular.reference c h.near q.short
    refine b.charge hv hc (div_nonneg c.positive.le (half_pos hb).le) ?_
    rw [div_mul_cancel₀ _ (half_pos hb).ne']
    exact hs

end RawMotion
end Room
end Gauge
end Critical.Shield.Method.Vary

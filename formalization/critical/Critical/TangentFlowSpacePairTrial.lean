import Critical.TangentFlowSpacePairLaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spacePairTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spacePairTrialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spacePairTrialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


open LinearFlow.Meter Lens.Annular

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem project_channels (π : ℕ → H →L[ℝ] RealTorusL2) {l : ℕ} (hj : l ≤ j) :
    (h.extendTape j l).comp (h.combined π j) =
       h.combined π l := by
  ext1 u
  funext i
  have hp := lt_of_lt_of_le i.isLt (Nat.succ_le_succ hj)
  simp only [extendTape,combined,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply,dif_pos hp,ContinuousLinearMap.proj_apply]
  rfl

variable {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
   {π : ℕ → H →L[ℝ] RealTorusL2}
   {b : Tangent.Motion (ℕ → Ω) Γ I H}
   [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
   [SecondCountableTopology (H →L[ℝ] ℝ)] {h}

def Swirls.truncate (r : h.Swirls π b ρ j) {l : ℕ} (hl : l ≤ j) :
    h.Swirls π b ρ l := by
  refine ⟨r.charts,r.budget,?_⟩
  filter_upwards [r.turns] with t ht
  intro i hi
  obtain ⟨k⟩ := ht i hi
  have hp := k.project (h.extendTape j l)
  simp only [h.truncate_record hl,h.project_channels π hl] at hp
  exact ⟨hp⟩

theorem Swirls.chargeAt (r : h.Swirls π b ρ j) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hu : (motionBudget s:ℝ)*‖h.combined π j‖ ≤ (β/2)^2 * Shot.speed m A) :
    let a := h.contact hj hy
    r.charts.Evolution a.G (((r.actual hj hu).motion).inverse a.G).L (Shot.speed m A) := by
  intro c
  have e : s.potentialAt j w = c.b.V := funext (h.potential j)
  have hc : Elliptic (s.potentialAt j w) c.G (c.S/β) := e.symm ▸ model c
  refine (r.actual hj hu).angular (s.potential_meas j w) hc (div_nonneg c.positive.le q.beta.le) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ q.beta,one_mul]
  exact (mul_le_of_le_one_left (half_pos q.beta).le (h.observation_time hj hy)).trans
    (half_le_self q.beta.le)

theorem Swirls.along (r : h.Swirls π b ρ j) {l : ℕ} (hl : l ≤ j)
    (hj : j ≤ s.grid.k) {x : ℝ} (hx : x ∈ s.grid.arc l) (hy : y ∈ s.grid.arc j)
    (hu : ∀ i ≤ s.grid.k, (motionBudget s:ℝ)*‖h.combined π i‖ ≤ (β/2)^2 * Shot.speed m A) :
    let a := h.contact (hl.trans hj) hx
    let d := h.contact hj hy
    StationaryDerivative ν₀ (fun z => (a.G z,d.G z))
      (fun z => (Shot.MotionData.sandwich (a.G z) (h.jointResponse π b ρ l z),
                 Shot.MotionData.sandwich (d.G z) (h.jointResponse π b ρ j z))) := by
  intro a d
  let p := r.truncate hl
  have he := p.chargeAt (hl.trans hj) hx (hu l (hl.trans hj))
  have hf := r.chargeAt hj hy (hu j hj)
  rw [← p.response (hl.trans hj) (hu l (hl.trans hj)),← r.response hj (hu j hj)]
  intro G D C hG hD
  exact (he.join hf).stationary hG hD

end Room
end Gauge
end Critical.Shield.Method.Vary

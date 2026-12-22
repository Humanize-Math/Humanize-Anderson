import Critical.AnnulusFreePrefix
import Critical.AnnulusFreeRotation
import Critical.AnnulusDirect
import Critical.AnnulusCycle
import Critical.AnnulusCriterion

/-! Unweighted covariance against the primitive in one chosen physical cell. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularProjectedIBPFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance whirlEarlierWienerCM : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance whirlEarlierWienerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open scoped ScoreNoise
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
   {π : ℕ → H →L[ℝ] RealTorusL2}
   {b : Tangent.Motion (ℕ → Ω) Γ I H}
   [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
   [SecondCountableTopology (H →L[ℝ] ℝ)]
open Lens.Annular LinearFlow.Meter

omit [CompleteSpace H] in
theorem Swirls.at_mode {h : s.Room w} (r : h.Swirls π b ρ j)
    (p : s.Shot y) (hj : s.grid.firstFace y ≤ j) :
    ∀ᵐ t ∂ρ, ∀ k ∈ b.active t,
      let D := fun z => (p.modeFunctional h 0 z).comp (h.jointRate π (s.grid.firstFace y) z)
      Integrable (fun z => D z (b.primitive t k.1 z)) ν₀ ∧
      Integrable (fun z => b.localY t k.1 z * p.observedMode 0 w z) ν₀ ∧
      (∫ z, D z (b.primitive t k.1 z) ∂ν₀) =
        ∫ z, b.localY t k.1 z * p.observedMode 0 w z ∂ν₀ := by
  let a := h.contact p.bound p.arc
  let z₀ := s.grid.firstFace y
  let q₀ := h.jointInput π p.bound
  have he : s.potentialAt z₀ w = a.b.V := funext (h.potential z₀)
  have hc : Elliptic (s.potentialAt z₀ w) a.G (a.S/β) :=
    he.symm ▸ model a
  have hm := Shot.inverse_strong (model a) (p.potential_strong h)
  have he' : (fun z => (p.modeFunctional h 0 z).comp (h.jointRate π z₀ z)) =
      (fun z => (Shot.modeForm w y 0).comp (Tangent.Region.compressed a.G q₀.rate z)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro V
    simp only [ContinuousLinearMap.comp_apply, p.mode_superpose h, jointRate,
      show z₀ ≤ s.grid.k from p.bound,dif_pos, Tangent.Region.compressed]
    rfl
  have hQ : ∀ᵐ z ∂ν₀, ‖Tangent.Region.compressed a.G q₀.rate z‖ ≤
      (a.S/β)^2*((motionBudget s:ℝ)*‖h.combined π z₀‖) := by
    apply Filter.Eventually.of_forall
    intro z
    exact ((Shot.MotionData.sandwich (a.G z)).opNorm_comp_le (q₀.rate z)).trans (mul_le_mul
      ((Shot.MotionData.sandwich_bound _).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((model a).upper z) 2))
      (q₀.rate_bound z) (norm_nonneg _) (sq_nonneg _))
  have hF := (p.modeLinear h 0).functional hm
    (noise_measured (L:=q₀.rate) q₀.measured_rate hm hc.compact).aestronglyMeasurable
    (fun _ => le_rfl) hQ
  filter_upwards [(r.earlier hj).turns,r.charts.regular] with t ht hr
  intro k hk
  obtain ⟨g⟩ := ht k hk
  have hrot := Tangent.Region.rotate_of_flow (p.modeLinear h 0) hm (fun _ => le_rfl) (g.cycle q₀ hc hm)
  rw [← he'] at hF hrot
  exact (r.charts.cell t k hk).unweighted (hr k hk) hF hrot

end Room
end Gauge
end Critical.Shield.Method.Vary

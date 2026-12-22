import Critical.TransitFrozenInput
import Critical.AnnulusResponseCost
import Critical.AnnulusAverage
import Critical.AnnulusSupported

/-! No direct contribution is made once the chosen Gaussian directions stop.
The variational field still propagates through all later masks. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenSquareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance transitFrozenSquareSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitFrozenSquareBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem evaluate_frozen {Z H : Type} [MeasurableSpace Z] [NormedAddCommGroup H]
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
theorem frozen_field_version {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [SecondCountableTopology H] (π : ℕ → H →L[ℝ] RealTorusL2)
    (hj : j ≤ s.grid.k) {U : (ℕ → Ω) → H} (hm : AEStronglyMeasurable U ν₀) :
    ∃ V : (ℕ → Ω) → Operator, (∀ x, Measurable (fun z => V z x)) ∧
      ∀ᵐ z ∂ν₀, V z = h.frozenNoise π j z (U z) := by
  let D := (h.frozenInput π hj).rate
  refine ⟨fun z => D z (hm.mk U z),?_,?_⟩
  · exact evaluate_frozen D (fun u x => ((h.frozenInput π hj).measured_rate u x).measurable)
      hm.stronglyMeasurable_mk
  · filter_upwards [hm.ae_eq_mk] with z hz
    rw [frozenNoise,dif_pos hj,hz]

theorem frozen_response_measured (e : Offsets W (h.channels j) b ρ A) {l : ℕ} (hl : l ≤ s.grid.k) :
    AEStronglyMeasurable (fun z => ‖h.frozenResponse (coord (j+1)) b ρ l z‖) ν₀ := by
  have hm : AEStronglyMeasurable (b.average ρ) ν₀ := e.measured.integral_prod_right'
  obtain ⟨V,hV,he⟩ := h.frozen_field_version (coord (j+1)) hl hm
  exact (RandomPrincipal.measurable_norm V hV).aestronglyMeasurable.congr
    (he.mono fun _ hz => congrArg norm hz)

theorem frozen_response_square (e : Offsets W (h.channels j) b ρ A) {l : ℕ} (hl : l ≤ s.grid.k)
    (hu : (motionBudget s:ℝ) * ‖h.combined (coord (j+1)) l‖ ≤ (β/2)^2 * Shot.speed m A) :
    Integrable (fun z => ‖h.frozenResponse (coord (j+1)) b ρ l z‖^2) ν₀ ∧
      (∫ z, ‖h.frozenResponse (coord (j+1)) b ρ l z‖^2 ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (crudePrice m*A) := by
  obtain ⟨c,hc,_⟩ := e.pack
  obtain ⟨hi,hb⟩ := c.norm_average
  let V := h.frozenResponse (coord (j+1)) b ρ l
  have hs : 0 ≤ Shot.speed m A := (Real.exp_pos _).le
  have he (z) : ‖V z‖^2 ≤ (Shot.speed m A)^2 * ‖b.average ρ z‖^2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (((h.frozenNoise (coord (j+1)) l z).le_opNorm _).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (((h.frozenNoise_bound (coord (j+1)) hl z).trans hu).trans
      (mul_le_of_le_one_left hs (by nlinarith only [q.beta,q.short]))) (norm_nonneg _)
  have ht := hi.const_mul ((Shot.speed m A)^2)
  have hv : Integrable (fun z => ‖V z‖^2) ν₀ := ht.mono' ((h.frozen_response_measured e hl).pow 2)
    (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he z)
  refine ⟨hv,(integral_mono hv ht he).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hb.trans hc) (sq_nonneg _)).trans ?_
  rw [Shot.speed,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hc' : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right hc' s.pos.le,s.pos]

theorem frozen_offsets_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
        {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))},
        Offsets W (h.channels j) b ρ A →
        let U := h.frozenResponse (coord (j+1)) b ρ
        ∀ l ≤ s.grid.k, Integrable (fun z => ‖U l z‖^2) (Seed.product P : Measure (ℕ → Ω)) ∧
          (∫ z, ‖U l z‖^2 ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (crudePrice m*A) := by
  filter_upwards [coord_small (W:=W) (B:=B) φ m] with A ha
  intro s w j h hc Γ I _ ρ _ b e _ l hl
  exact h.frozen_response_square e hl (ha h hc _ _ hl)

end Room
end Gauge
end Critical.Shield.Method.Vary

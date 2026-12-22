import Critical.AnnulusFourthCells
import Critical.AnnulusGridMoments

/-! A fourth moment on the entire probability space, including the unsafe set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFourthGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annularFourthGridSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularFourthGridBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise




variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}


omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure ρ] in
theorem fourth_response
    (hm : AEStronglyMeasurable (b.average ρ) ν₀)
    (hi : Integrable (fun z => ‖b.average ρ z‖^4) ν₀)
    (hb : (∫ z, ‖b.average ρ z‖^4 ∂ν₀) ≤ Real.exp (97*A))
    {l : ℕ} (hl : l ≤ s.grid.k)
    (hu : (motionBudget s:ℝ) * ‖h.combined (coord (j+1)) l‖ ≤ (β/2)^2 * Shot.speed m A) :
    let U := h.jointResponse (coord (j+1)) b ρ
    Integrable (fun z => ‖U l z‖^4) ν₀ ∧
      (∫ z, ‖U l z‖^4 ∂ν₀) ≤ Real.exp (2*crudePrice m*A) := by
  let V := h.jointResponse (coord (j+1)) b ρ l
  obtain ⟨R,hR,he⟩ := h.field_version (coord (j+1)) hl hm
  have hV : AEStronglyMeasurable (fun z => ‖V z‖) ν₀ :=
    (RandomPrincipal.measurable_norm R hR).aestronglyMeasurable.congr
      (he.mono fun _ hz => congrArg norm hz)
  have hs : 0 ≤ Shot.speed m A := (Real.exp_pos _).le
  have hh (z) : ‖V z‖^4 ≤ (Shot.speed m A)^4 * ‖b.average ρ z‖^4 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (((h.jointRate (coord (j+1)) l z).le_opNorm _).trans ?_) 4
    exact mul_le_mul_of_nonneg_right (((h.jointRate_bound (coord (j+1)) hl z).trans hu).trans
      (mul_le_of_le_one_left hs (by nlinarith only [q.beta,q.short]))) (norm_nonneg _)
  have ht := hi.const_mul ((Shot.speed m A)^4)
  have hv : Integrable (fun z => ‖V z‖^4) ν₀ := ht.mono' (hV.pow 4)
    (.of_forall fun z => by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hh z)
  refine ⟨hv,(integral_mono hv ht hh).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hs _)).trans ?_
  rw [Shot.speed,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hc' : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right hc' s.pos.le,s.pos]

local notation "γ" => gaussianReal 0 1

theorem GridMotion.fourth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.GridMotion j Γ I),
        (∀ i t x, |d.measures.G i t x| ≤ Real.exp (10*A)) →
        ∀ l ≤ s.grid.k, Integrable (fun z => ‖d.response l z‖^4)
          (Seed.product P : Measure (ℕ → Ω)) ∧ (∫ z, ‖d.response l z‖^4
            ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (2*crudePrice m*A) := by
  filter_upwards [coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (2:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (∫ x, Tangent.Motion.unitCost x ∂γ))]
    with A ha hA hu
  intro s w j h hc Γ I _ d hb l hl
  obtain ⟨hi,hd⟩ := (d.pairs.stencil j).fourth (ρ:=(d.offset : Measure Γ))
    d.measures hA hu hb
  have hm := (d.offsets (by linarith only [hA])).measured.integral_prod_right'
  exact h.fourth_response (b:=d.perturb) (ρ:=(d.offset : Measure Γ)) hm hi hd hl (ha h hc _ _ hl)

end Room
end Gauge
end Critical.Shield.Method.Vary


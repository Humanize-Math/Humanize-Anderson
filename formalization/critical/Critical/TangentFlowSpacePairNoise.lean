import Critical.TangentFlowSpacePairRoute
import Critical.AnnulusAverage
import Critical.AnnulusEvenUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spacePairNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spacePairNoiseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spacePairNoiseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


open LinearFlow.Meter Lens.Annular

namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (b : h.RawMotion j Γ I)

theorem cost_second (ha : 1 ≤ A) {l : ℕ} (hl : l ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.combined (coord (j+1)) l‖ ≤
      Real.exp ((historyExponent m+7)*A)) :
    Even.Capped ν₀ 2 (b.response l) (Real.exp ((historyExponent m+33)*A)) := by
  obtain ⟨r⟩ := b.swirls ha
  have he := r.charts.norm_average
  have hx : Even.Bound ν₀ 2 (b.perturb.average (b.offset : Measure Γ))
      (Real.exp (26*A)) := by
    refine Even.Bound.of_moment (by decide) (Real.exp_pos _).le b.measured he.1
      (he.2.trans (r.budget.trans_eq ?_))
    rw [sq,← Real.exp_add]
    ring_nf
  rw [show (historyExponent m+33)*A = (historyExponent m+7)*A + 26*A by ring,Real.exp_add]
  refine hx.capped.weighted (Real.exp_pos _).le (.of_forall fun z => ?_)
  exact ((h.jointRate (coord (j+1)) l z).le_of_opNorm_le
    ((h.jointRate_bound (coord (j+1)) hl z).trans hu) _)

end RawMotion

theorem coordinate_small (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ n : ℕ, ∀ j ≤ s.grid.k,
      (motionBudget s : ℝ) * ‖h.combined (coord n) j‖ ≤ Real.exp ((historyExponent m+7)*A) := by
  let R := sizeRate φ + sizeRate m.d.φ
  have hr : 0 ≤ R := add_nonneg (sizeRate_nn φ) (sizeRate_nn m.d.φ)
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (responseRate m * R)),
    channels_rate (W:=W) (B:=B) φ m] with A ha he hq
  intro s w h hc n j hj
  let π := coord n
  have hu : ‖h.combined π j‖ ≤ R*Real.exp (6*A) :=
    h.combined_bound j π (coord_le n) (mul_nonneg hr (Real.exp_pos _).le) (hq h hc j hj)
  refine (mul_le_mul (motion_rate s ha) hu (norm_nonneg (h.combined π j))
    (mul_nonneg (Real.exp_pos _).le (responseRate_nn m))).trans ?_
  calc
    _ = responseRate m * R * Real.exp (historyExponent m*A + 6*A) := by
      rw [Real.exp_add];ring
    _ ≤ Real.exp A * Real.exp (historyExponent m*A + 6*A) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; ring_nf

end Room
end Gauge
end Critical.Shield.Method.Vary

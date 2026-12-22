import Critical.TransitHeatLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatSelectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

theorem Shot.Backheat.window_norm {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {M K : ℝ} {Y : Z → ℝ} {T : Z → UnitTorusOperator}
    (hm : AEStronglyMeasurable T μ) (hc : Cost μ (fun z => Y z^2) M)
    (hb : ∀ z, ‖T z‖ ≤ K*Y z) :
    Cost μ (fun z => ‖T z‖^2) (K*M) := by
  have hh (z) : ‖T z‖^2 ≤ K^2*Y z^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2).trans_eq (mul_pow _ _ _)
  have he := bill_scale hc K
  have ht : Integrable (fun z => ‖T z‖^2) μ :=
    he.1.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable hm)
      (.of_forall fun z => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hh z))
  exact ⟨ht,(integral_mono ht he.1 hh).trans he.2⟩

/-- Finite deterministic list of candidate earlier faces. The local choice can
depend on the sample. It need not be a random variable. -/
theorem Shot.Backheat.choices {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z}
    {f : I → Z → ℝ} {E : Z → ℝ} {M K : ℝ}
    (hc : ∀ i, ∃ G : Z → ℝ, (∀ z, f i z^2 ≤ G z) ∧ Cost μ G M)
    (hn : ∀ z, 0 ≤ E z) (hp : ∀ᵐ z ∂μ, ∃ i, E z ≤ K*f i z) :
    ∃ G : Z → ℝ, (∀ z, 0 ≤ G z) ∧ Cost μ G ((Fintype.card I:ℝ)*(K*M)) ∧
      ∀ᵐ z ∂μ, E z^2 ≤ G z := by
  choose G hg hh using hc
  refine finite_bill (fun i => bill_scale (hh i) K)
    (fun i z => mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (hg i z))) ?_
  filter_upwards [hp] with z hz
  obtain ⟨i,hi⟩ := hz
  refine ⟨i,(pow_le_pow_left₀ (hn _) hi 2).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hg i z) (sq_nonneg _)


end Gauge
end Critical.Shield.Method.Vary

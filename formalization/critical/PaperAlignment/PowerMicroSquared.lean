import PaperAlignment.PowerMicroWeight

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Tangent.Even
variable {Y H : Type} [MeasurableSpace Y] [NormedAddCommGroup H] {μ : Measure Y}
    {f : Y → H} {C : ℝ} {n : ℕ}

theorem squareBound (hn : n ≠ 0) (h : Bound μ (2*n) f C) :
    Bound μ n (fun z => ‖f z‖^2) (C^2) := by
  refine Bound.of_moment hn (sq_nonneg _) (h.measured.norm.aemeasurable.pow_const 2 |>.aestronglyMeasurable) ?_ ?_
  · simpa only [Real.norm_of_nonneg (sq_nonneg _),← pow_mul] using
      h.mem.integrable_norm_pow (show 2*n ≠ 0 by omega)
  simpa only [Real.norm_of_nonneg (sq_nonneg _),← pow_mul] using h.moment (show 2*n ≠ 0 by omega)

theorem sqrtBound (hn : n ≠ 0) (hC : 0 ≤ C) (hm : AEStronglyMeasurable f μ)
    (h : Bound μ n (fun z => ‖f z‖^2) (C^2)) : Bound μ (2*n) f C := by
  refine Bound.of_moment (by omega) hC hm ?_ ?_
  · simpa only [Real.norm_of_nonneg (sq_nonneg _),← pow_mul] using h.mem.integrable_norm_pow hn
  simpa only [Real.norm_of_nonneg (sq_nonneg _),← pow_mul] using h.moment hn

theorem multiplicationBound [IsFiniteMeasure μ] {F : Y → C(UnitTorus,ℂ)}
    (hn : n ≠ 0) (hC : 0 ≤ C)
    (hm : StronglyMeasurable F)
    (hf : ∀ x : UnitTorus, Bound μ (2*n) (fun z => F z x) C)
    (u : UV) :
    Bound μ (2*n) (fun z => torusMultiplication (F z) u) (‖u‖*C) := by
  have he : Continuous (fun G : C(UnitTorus,ℂ) => torusMultiplication G u) :=
    (torusMultiplicationCLM (L:=1)).continuous.clm_apply continuous_const
  refine sqrtBound hn (by positivity) (he.comp_stronglyMeasurable hm).aestronglyMeasurable ?_
  rw [mul_pow]
  exact vectorBound hn (sq_nonneg _) hm (fun x => squareBound hn (hf x)) u
end Critical.Shield.Method.Vary.Gauge.Room
end

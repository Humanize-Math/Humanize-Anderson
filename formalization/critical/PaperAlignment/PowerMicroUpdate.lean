import PaperAlignment.PowerMicroLayer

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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem update_piece (T : Op) (hT : ‖T‖ ≤ 1) (g : C(UnitTorus,ℂ))
    (hM : 0 ≤ M) (ht : 0 < t) (u : UV) :
    ‖Screen.correction M t T (torusMultiplication g) u‖ ≤ M/t * ‖torusMultiplication g (T u)‖ := by
  rw [Screen.correction,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ M/t),ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  refine mul_le_mul_of_nonneg_left ((T.adjoint.le_opNorm _).trans ?_) (by positivity)
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hT

theorem update_bound (h : s.Room w) (hj : j < s.grid.k)
    {n : ℕ} (hn : n ≠ 0)
    (hh : ∀ y, Bound ν₀ (2*n) (fun z => h.maskComplex j z y) (1/Real.sqrt A))
    (u : UV) :
    Bound ν₀ (2*n) (fun z => s.update j (h.mask j z) u)
      (‖u‖*(q.setup.M/(Real.sqrt A*s.startTime))) := by
  let τ := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  let T := Screen.CutHeat.operator
    (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable τ) (Seed.χ_range τ)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
      (by positivity : 0 < Real.sqrt τ/20) (χ_measurable _) (χ_range _) (χ_inner ht)).contract
  have hs : s.startTime ≤ τ := s.grid.first _ hj
  have hh' := multiplicationBound hn (by positivity : 0 ≤ 1/Real.sqrt A)
    (h.maskComplex_meas j) hh (T u)
  have hm : Continuous (fun G => s.update j G u) :=
    (s.update j).continuous.clm_apply continuous_const
  refine (hh'.weighted (div_nonneg hM ht.le)
    ((hm.comp_stronglyMeasurable (h.mask_meas j)).aestronglyMeasurable)
    (.of_forall fun z => update_piece T hf (h.maskComplex j z) hM ht u)).mono ?_
  have hu := (T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  refine (mul_le_mul (div_le_div_of_nonneg_left hM s.startTime_pos hs)
    (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity) (div_nonneg hM s.startTime_pos.le)).trans_eq ?_
  ring
end Critical.Shield.Method.Vary.Gauge.Room
end

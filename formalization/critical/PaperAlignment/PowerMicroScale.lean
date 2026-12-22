import PaperAlignment.PowerMicroEnergy

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)

def cost (φ : UnitTorusMollifier) : ℝ :=
  (2*(φ.radius+2))^2 * (2*4^2*mollifierCap φ)

theorem cost_nn (φ : UnitTorusMollifier) : 0 ≤ cost φ := by
  have := mollifierCap_nn φ
  unfold cost
  positivity

theorem energy_bound (φ : UnitTorusMollifier) (k : ℕ) (hε : 0 < ε) (hlim : ε ≤ 1) (y : UnitTorus)
    (hρ : 0 < ρ) (hr : ρ ≤ ε) (hn : 0 < n) :
    Bound (insideRefresh W y ρ) n (energy W φ k ε)
      ((cost φ * Real.sqrt (2*n) * (ρ/ε)^2)^2) := by
  letI : IsProbabilityMeasure (insideRefresh W y ρ) := by unfold insideRefresh; infer_instance
  let r := ε*(φ.radius+2)
  have h₀ : ε*φ.radius + ρ < r := by unfold r; linarith only [hε,hr]
  have hpos : 0 < r := by have := φ.radius_nonneg; unfold r; positivity
  let C := 2*Real.sqrt (2*n)*((4*ρ)^2*(mollifierCap φ/ε^4))
  let G := fun w : Pair × UnitTorus => ‖noiseDiff W φ k ε w‖^2
  have hm : Measurable G := (noiseDiff_meas W φ k ε).norm.pow_const 2
  have hB := Bound.set_average (F:=G) (μ:=insideRefresh W y ρ) (ρ:=volume)
    hn.ne' (sq_nonneg C) (fun _ _ => hm.aestronglyMeasurable)
    (fun x => bound_square (noiseDiff_cost W φ k hε hlim x y hρ hn) hn) (Metric.ball y r)
  apply (hB.major (g:=energy W φ k ε) (energy_meas W φ k ε).aestronglyMeasurable
    ((energy_local W φ k hε y h₀).mono fun _ hz => (congrArg norm hz).le)).mono
  refine (mul_le_mul_of_nonneg_right (Seed.ball_upper y hpos) (sq_nonneg C)).trans_eq ?_
  unfold cost r C
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end

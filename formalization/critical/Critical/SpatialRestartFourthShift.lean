import Critical.SpatialRestartFourthSlot

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}


theorem scale_shift (hs : Small s) (hr : Small r) (hl : s ≤ r) (hu : r^2 ≤ 3*s^2)
    (ht : 0 < ξ) (hk : 0 < κ) (he : 2*Real.pi*ξ ≤ 2*κ/3)
    (x : UnitTorus) (u : UV) :
    W x s κ u/s^2 ≤ (3*Real.exp ξ)*(W x r ξ u/r^2) := by
  have hp := hs.pos
  have hp' := hr.pos
  rw [div_le_iff₀ (by positivity)]
  refine (W_slow hr hs hl ht hk he x u).trans ?_
  have h := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (Real.exp_pos ξ).le (div_nonneg (W_nn x r ξ u) (sq_nonneg r)))
  have heq : r^2*(W x r ξ u/r^2) = W x r ξ u := mul_div_cancel₀ _ (by positivity)
  linarith only [h,congrArg (fun w => Real.exp ξ*w) heq]

theorem cost_shift (hs : Small s) (hr : Small r) (hl : s ≤ r) (hu : r^2 ≤ 3*s^2)
    (ht : 0 < ξ) (hk : 0 < κ) (he : 2*Real.pi*ξ ≤ 2*κ/3)
    (u : UV) :
    cost s κ u/s^2 ≤ (3*Real.exp ξ)*(cost r ξ u/r^2) := by
  have hp := hs.pos
  have hp' := hr.pos
  simp only [div_eq_inv_mul,←mul_assoc]
  rw [cost,cost,← four_scale (W_cts s κ u) (by positivity : 0 ≤ (s^2)⁻¹),
    ← four_scale (W_cts r ξ u) (by positivity : 0 ≤ 3*Real.exp ξ*(r^2)⁻¹)]
  refine four_mono (continuous_const.mul (W_cts _ _ _))
    (fun x => mul_nonneg (by positivity) (W_nn x _ _ _)) (fun x => ?_)
  simpa only [div_eq_inv_mul,←mul_assoc] using scale_shift hs hr hl hu ht hk he x u

theorem upper_width (t : ℝ) (hi : 1 ≤ i) :
    width t i ^ 2 ≤ Real.exp t^2 := by
  rw [width_sq]
  have h := stage_mono t hi
  have hh : stage t 1 = Real.exp t^2/4 := by rw [stage,two_mul,Real.exp_add,pow_one,sq]
  linarith only [h,hh,sq_nonneg (Real.exp t)]

theorem slope_step (o : Optic Z β) (t : ℝ) (i : ℕ) :
    3*(slope o t i * stepRadius t i) ≤ o.κ := by
  have hp : 3*(slope o t i * stepRadius t i) ≤ o.ξ := by
    linarith only [mul_le_mul_of_nonneg_left (spread t i).1 (slope_pos o t i).le,
      slope_small o t i]
  linarith only [hp,o.half,o.he,o.hi,o.slow,mul_le_mul_of_nonneg_right Real.two_le_pi o.hi.le]

end Critical.Shield.Spatial.Quartic

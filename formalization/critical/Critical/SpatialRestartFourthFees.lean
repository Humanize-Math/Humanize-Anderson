import Critical.SpatialRestartFourthAcross
import Critical.SpatialRestartFourthMotion
import Critical.SpatialRestartFourthJacketCost
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticFeesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def volumeFee (κ : ℝ) (hk : 0 < κ) := (window_mass hk).choose

theorem volumeFee_pos (κ : ℝ) (hk : 0 < κ) : 0 < volumeFee κ hk :=
  (window_mass hk).choose_spec.1

theorem bounded_data (hs : Small s) (hk : 0 < κ) (u : UV) :
    cost s κ u^4 ≤ volumeFee κ hk * s^4 * ‖u‖^4 := by
  refine (cost_bound hs hk u ((window_mass hk).choose_spec.2 hs.pos)
    (fun x => W_ceiling hs hk.le x u)).trans_eq ?_
  unfold volumeFee
  ring

theorem free_cost (hs : Small s) (hk : 0 < κ) (f : Field) :
    (cost s κ (l2 f) / s^2)^4 ≤ volumeFee κ hk ^2 * mass f := by
  have hp := hs.pos
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact (cost_smooth hs hk f (volumeFee_pos κ hk)
    ((window_mass hk).choose_spec.2 hp)).trans_eq (by ring)

theorem readL2 (h : Channel a W₀ j (Real.exp t) M hG) (v : UV) (i : ℕ) :
    l2 (reads hG v t i) = heat a.a ((width t i)^2/2) v := by
  rw [h.symbol,width_sq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Lp.ext ((l2_ae _).trans (value_ae hG (stage_pos t i) v))

theorem domain_fee (hs : Small s) (hk : 0 < κ) (hw : s ≤ w) (hu : ‖u‖ ≤ C) :
    cost s κ u ^ 4 ≤ (volumeFee κ hk * C^4)*w^4 := by
  have hp := hs.pos
  refine (bounded_data hs hk u).trans ?_
  rw [mul_right_comm _ (s^4)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 4)
    (volumeFee_pos _ hk).le) (pow_le_pow_left₀ hp.le hw 4) (by positivity)
    (mul_nonneg (volumeFee_pos _ hk).le (by positivity))

theorem abstract_four_sum {a b x y : ℝ} (h : 0 ≤ x) (hu : x ≤ a*y+b) : x^4 ≤ 8*a^4*y^4+8*b^4 :=
  (pow_le_pow_left₀ h hu 4).trans ((sum_fourth _ _).trans_eq (by ring))

end Critical.Shield.Spatial.Quartic

import Critical.SpatialRestartFourthLeak

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def coating (κ B δ : ℝ) := (1+B/tax κ)^4 * δ

theorem coating_nn (κ B : ℝ) (hD : 0 ≤ D) : 0 ≤ coating κ B D :=
  mul_nonneg (by positivity) hD

theorem coat_fee {R : ℝ}
    (hj : four (jacket s κ A u) ≤ (1+B/tax κ) * cost s κ u)
    (hu : cost s κ u^4 ≤ D*R) :
    four (jacket s κ A u)^4 ≤ coating κ B D * R := by
  refine (pow_le_pow_left₀ (four_nonneg _) hj 4).trans ?_
  rw [mul_pow,coating,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem shifted_cost (o : Optic Z β)
    (hs : Small (stepRadius t i)) (hr : Small (width t i))
    {R : ℝ} (hu : (cost (width t i) o.ξ u/(width t i)^2)^4 ≤ D*R) :
    (cost (stepRadius t i) o.κ u/(stepRadius t i)^2)^4 ≤ (3*Real.exp o.ξ)^4*D*R := by
  have hc := cost_shift hs hr (spread t i).1 (spread t i).2.1 o.hi o.hk
    (by linarith only [o.half,o.slow,o.hk]) u
  refine (pow_le_pow_left₀ (div_nonneg (cost_nn _ _ _) (sq_nonneg _)) hc 4).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem extra_fee (o : Optic (Space Ω) β)
    (a : Course (Space Ω) m) (j : ℕ) (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) {R : ℝ}
    (h₁ : four (jacket (width t i) o.ξ (slope o t i) (behind a j (width t i) z v))^4 ≤ C*R)
    (h₂ : four (jacket (stepRadius t i) o.κ (slope o t i) (behind a j (stepRadius t i) z v))^4 ≤ D*R) :
    four (extra o a j t z v i)^4 ≤ pairFee (expenseR o q) (expenseS o) C D * R := by
  apply pair_bound (four_nonneg _) _ h₁ h₂
  rw [← four_scale (jacket_cts _ _ _ _) (expenseR_nn _ _),
    ← four_scale (jacket_cts _ _ _ _) (expenseS_nn _ q.beta)]
  exact four_add (continuous_const.mul (jacket_cts _ _ _ _))
    (continuous_const.mul (jacket_cts _ _ _ _))

end Critical.Shield.Spatial.Quartic

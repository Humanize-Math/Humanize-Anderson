import Critical.AnnulusPowerLeak

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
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



def coating16 (κ B δ : ℝ) := (1+B/tax κ)^16 * δ

theorem coating16_nn (κ B : ℝ) (hD : 0 ≤ D) : 0 ≤ coating16 κ B D :=
  mul_nonneg (by positivity) hD

theorem coat_fee16 {R : ℝ}
    (hj : sixteen (jacket s κ A u) ≤ (1+B/tax κ) * cost16 s κ u)
    (hu : cost16 s κ u^16 ≤ D*R) :
    sixteen (jacket s κ A u)^16 ≤ coating16 κ B D * R := by
  refine (pow_le_pow_left₀ (sixteen_nonneg _) hj 16).trans ?_
  rw [mul_pow,coating16,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem shifted_cost16 (o : Optic Z β)
    (hs : Small (stepRadius t i)) (hr : Small (width t i))
    {R : ℝ} (hu : (cost16 (width t i) o.ξ u/(width t i)^2)^16 ≤ D*R) :
    (cost16 (stepRadius t i) o.κ u/(stepRadius t i)^2)^16 ≤ (3*Real.exp o.ξ)^16*D*R := by
  have hc := cost16_shift hs hr (spread t i).1 (spread t i).2.1 o.hi o.hk
    (by linarith only [o.half,o.slow,o.hk]) u
  refine (pow_le_pow_left₀ (div_nonneg (cost16_nn _ _ _) (sq_nonneg _)) hc 16).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem extra_fee16 (o : Optic (Space Ω) β)
    (a : Course (Space Ω) m) (j : ℕ) (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) {R : ℝ}
    (h₁ : sixteen (jacket (width t i) o.ξ (slope o t i) (behind a j (width t i) z v))^16 ≤ C*R)
    (h₂ : sixteen (jacket (stepRadius t i) o.κ (slope o t i) (behind a j (stepRadius t i) z v))^16 ≤ D*R) :
    sixteen (extra o a j t z v i)^16 ≤ pairFee16 (expenseR o q) (expenseS o) C D * R := by
  apply pair_bound16 (sixteen_nonneg _) _ h₁ h₂
  rw [← sixteen_scale (jacket_cts _ _ _ _) (expenseR_nn _ _),
    ← sixteen_scale (jacket_cts _ _ _ _) (expenseS_nn _ q.beta)]
  exact sixteen_add (continuous_const.mul (jacket_cts _ _ _ _))
    (continuous_const.mul (jacket_cts _ _ _ _))

end Critical.Shield.Spatial.Quartic

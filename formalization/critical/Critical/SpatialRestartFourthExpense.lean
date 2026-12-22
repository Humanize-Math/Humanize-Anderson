import Critical.SpatialRestartFourthBare

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticExpenseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def expenseR (o : Optic Z β) (q : Plan β) := cellFee o q * (3*Real.exp o.ξ) * (2/β)
def expenseS (o : Optic Z β) := 6*o.C/β

theorem expenseR_nn (o : Optic Z β) (q : Plan β) : 0 ≤ expenseR o q :=
  mul_nonneg (mul_nonneg (cellFee_nn _ _) (by positivity)) (div_nonneg (by norm_num) q.beta.le)

theorem expenseS_nn (o : Optic Z β) (hβ : 0 < β) : 0 ≤ expenseS o :=
  div_nonneg (mul_nonneg (by norm_num) o.hc) hβ.le

def drift (o : Optic (Space Ω) β) (a : Course (Space Ω) m) (j : ℕ) (t : ℝ)
    (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) (y : UnitTorus) :=
  expenseR o q * W y (width t i) o.ξ (behind a j (width t i) z v) +
  expenseS o * W y (stepRadius t i) o.κ (behind a j (stepRadius t i) z v)

def extra (o : Optic (Space Ω) β) (a : Course (Space Ω) m) (j : ℕ) (t : ℝ)
    (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) (x : UnitTorus) :=
  expenseR o q * jacket (width t i) o.ξ (slope o t i) (behind a j (width t i) z v) x +
  expenseS o * jacket (stepRadius t i) o.κ (slope o t i) (behind a j (stepRadius t i) z v) x

theorem extra_nn (o : Optic (Space Ω) β) (a : Course (Space Ω) m) (j : ℕ) (t : ℝ)
    (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) (x : UnitTorus) :
    0 ≤ extra o a j t z v i x :=
  add_nonneg (mul_nonneg (expenseR_nn _ _) (jacket_nn _ _ _ _ _))
    (mul_nonneg (expenseS_nn _ q.beta) (jacket_nn _ _ _ _ _))

theorem extra_cts (o : Optic (Space Ω) β) (a : Course (Space Ω) m) (j : ℕ) (t : ℝ)
    (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) :
    Continuous (extra o a j t z v i) :=
  (continuous_const.mul (jacket_cts _ _ _ _)).add (continuous_const.mul (jacket_cts _ _ _ _))

theorem extra_move (o : Optic (Space Ω) β) (h : Channel a W₀ j (Real.exp t) M hG)
    (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) (x y : UnitTorus) :
    window (slope o t i) x y * drift o a j t z v i y ≤ extra o a j t z v i x := by
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have hc := slope_pos o t i
  have h₁ := wrapped hr o.hi.le hc.le (by linarith only [slope_small o t i]) x y
    (behind a j (width t i) z v)
  have h₂ := wrapped (step_small h i) o.hk.le hc.le (slope_step o t i) x y
    (behind a j (stepRadius t i) z v)
  unfold drift extra
  rw [mul_add,mul_left_comm _ (expenseR _ _),mul_left_comm _ (expenseS _)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (expenseR_nn _ _))
    (mul_le_mul_of_nonneg_left h₂ (expenseS_nn _ q.beta))

end Critical.Shield.Spatial.Quartic

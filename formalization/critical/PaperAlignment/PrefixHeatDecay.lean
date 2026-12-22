import PaperAlignment.PrefixHeatGain

/-! The exact smoothing relation and both decay rates for the normalized endpoint profile. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance thinDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thinDecayProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


def observe_σ (x : ℝ) (F : Data n) :=
  if n = 2 then ordinaryCumulantNorm n (Real.exp x) (removeCumulantDiagonal (σₕ * radiusTime x) F)
  else ordinaryCumulantNorm n (Real.exp x) F

theorem observe_nonneg_σ (x : ℝ) (F : Data n) : 0 ≤ observe_σ (n := n) x F := by
  unfold observe_σ
  split <;> exact scaledCumulantNorm_nonneg (Real.exp_pos _) _ _

def Exact_σ (F : ℝ → Relative n) (x : ℝ) : Prop :=
  Measurable (F x) ∧ (∃ B, ∀ z, ‖F x z‖ ≤ B) ∧ ∀ {y : ℝ}, x < y →
    F y = compactRelativeSmoothing4 1 (σₕ*((Real.exp y)^2-(Real.exp x)^2)) (F x)

def DecayRate_σ (n : ℕ) (C : ℝ) : Prop :=
  ∀ {x y : ℝ}, x ≤ y → ∀ {F : ℝ → Data n}, Exact_σ F x →
    observe_σ (n := n) y (F y) ≤ C * Real.exp (-(y-x)) * rawCost (n := n) x (F x)

theorem decay_rate_σ (hn : n = 2 ∨ n = 3) : ∃ C : ℝ, 0 ≤ C ∧ DecayRate_σ n C := by
  rcases hn with rfl|rfl
  · obtain ⟨C,hC,h⟩ := gain_σ
    refine ⟨C,hC,?_⟩
    intro x y hxy F he
    exact h hxy he.1 he.2.1 (fun e => congrArg F e) he.2.2
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_heatTransport (n := 5) (L := 1)
    ζ₀.pos
  refine ⟨C+1,by positivity,?_⟩
  intro x y hxy F he
  rw [observe_σ,if_neg (by decide : (3:ℕ) ≠ 2),rawCost]
  have hp := raw_nonneg (n := 3) x (F x)
  rcases hxy.eq_or_lt with rfl|hxy
  · rw [sub_self,neg_zero,Real.exp_zero,mul_one]
    exact le_mul_of_one_le_left hp (le_add_of_nonneg_left hC)
  obtain ⟨hm,⟨B,hB⟩,ht⟩ := he
  rw [ht hxy]
  have hh := h (Real.exp_pos _) (Real.exp_lt_exp.mpr hxy) (-2) (F x) hm hB
  have hr : (Real.exp y / Real.exp x)^(-2:ℤ) ≤ Real.exp (-(y-x)) := by
    rw [← Real.exp_sub,show (-2:ℤ) = -((2:ℕ):ℤ) from rfl,zpow_neg,zpow_natCast,
      ← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    norm_num
    linarith only [hxy]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hr (by positivity) (by positivity)) hp)


end Critical.Shield.Alarm.Mass.Force.Mean.PairPath

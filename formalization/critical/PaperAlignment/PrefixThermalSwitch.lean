import PaperAlignment.PrefixThermalExact
import Critical.PairSourceChange

/-! Projection after a change of trajectory preserves the same heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthSwitchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthSwitchProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


theorem Exact_σ.integrable {F : ℝ → Relative n} (h : Exact_σ F x) : Integrable (F x) := by
  obtain ⟨B,hB⟩ := h.2.1
  exact (integrable_const B).mono' h.1.aestronglyMeasurable (.of_forall hB)

theorem Exact_σ.sub {F G : ℝ → Relative n} (h : Exact_σ F x) (g : Exact_σ G x) :
    Exact_σ (fun u z => F u z - G u z) x := by
  obtain ⟨A,hA⟩ := h.2.1
  obtain ⟨B,hB⟩ := g.2.1
  refine ⟨h.1.sub g.1,⟨A+B,fun z => (norm_sub_le _ _).trans (add_le_add (hA z) (hB z))⟩,?_⟩
  intro y hxy
  have hp : 0 < σₕ*((Real.exp y)^2-(Real.exp x)^2) := mul_pos
    ζ₀.pos (sub_pos.mpr (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hxy)
      (Real.exp_pos _).le (by decide)))
  have he := compactRelativeSmoothing4_sub_const_mul hp h.integrable g.integrable 1
  simp only [one_mul] at he
  dsimp only
  rw [h.2.2 hxy,g.2.2 hxy,he]

theorem remove_i_σ {F : Relative n} (hf : Integrable F) (x : ℝ) :
    Integrable (removeCumulantDiagonal (σₕ * radiusTime x) F) :=
  hf.sub ((compactDiagonalProfile4_integrable_mass (n := n) 1 (short_time x)).1.ofReal.const_mul _)

theorem observe_sub_σ {F G : Data n} (hf : Integrable F) (hg : Integrable G) (x : ℝ) :
    observe_σ (n := n) x F ≤ observe_σ (n := n) x G +
      observe_σ (n := n) x (fun z => F z-G z) := by
  let t := σₕ * radiusTime x
  have he (z) : F z = G z + (F z-G z) := by abel
  have he' (z) : removeCumulantDiagonal t F z = removeCumulantDiagonal t G z +
      removeCumulantDiagonal t (fun w => F w-G w) z := by
    simp only [removeCumulantDiagonal,compactDiagonalProjection4,integral_sub hf hg]
    ring
  unfold observe_σ
  split
  · have hh := scaledCumulantNorm_add_le (Real.exp_pos x) (4-2*(n:ℤ))
      (remove_i_σ hg x) (remove_i_σ (hf.sub hg) x)
    refine le_trans (le_of_eq ?_) hh
    exact congrArg (scaledCumulantNorm _ _) (funext he')
  · have hh := scaledCumulantNorm_add_le (Real.exp_pos x) (4-2*(n:ℤ)) hg (hf.sub hg)
    refine le_trans (le_of_eq ?_) hh
    exact congrArg (scaledCumulantNorm _ _) (funext he)

theorem DecayRate_σ.change {C : ℝ} (h : DecayRate_σ n C) (hC : 0 ≤ C)
    (hxy : x ≤ y) {F G : ℝ → Data n}
    (hf : Exact_σ F x) (hg : Exact_σ G x) (hi : Integrable (F y)) (hj : Integrable (G y)) :
    observe_σ (n := n) y (F y) ≤ observe_σ (n := n) y (G y) +
      C * rawCost (n := n) x (fun z => F x z - G x z) := by
  have hh := h hxy (hf.sub hg)
  have he := mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hxy)))
  exact (observe_sub_σ (n := n) hi hj y).trans
    (add_le_add (le_refl _) (hh.trans (mul_le_mul_of_nonneg_right he
      (raw_nonneg (n := n) x _))))

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath

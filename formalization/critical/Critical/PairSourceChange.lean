import Critical.PairSourceDegree
import FixedMass.PhysicalThirdDefectTransport

/-! Exact transport and the triangle inequality for a jump, including
the subtraction of the diagonal covariance. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceChangeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 500000


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


theorem Exact.integrable {F : ℝ → Relative n} (h : Exact F x) : Integrable (F x) := by
  obtain ⟨B,hB⟩ := h.2.1
  exact (integrable_const B).mono' h.1.aestronglyMeasurable (.of_forall hB)

theorem Exact.sub {F G : ℝ → Relative n} (h : Exact F x) (g : Exact G x) :
    Exact (fun u z => F u z - G u z) x := by
  obtain ⟨A,hA⟩ := h.2.1
  obtain ⟨B,hB⟩ := g.2.1
  refine ⟨h.1.sub g.1,⟨A+B,fun z => (norm_sub_le _ _).trans (add_le_add (hA z) (hB z))⟩,?_⟩
  intro y hxy
  have hp : 0 < 1/16*((Real.exp y)^2-(Real.exp x)^2) := mul_pos
    (by norm_num) (sub_pos.mpr (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hxy)
      (Real.exp_pos _).le (by decide)))
  have he := compactRelativeSmoothing4_sub_const_mul hp h.integrable g.integrable 1
  simp only [one_mul] at he
  dsimp only
  rw [h.2.2 hxy,g.2.2 hxy,he]

theorem remove_i {F : Relative n} (hf : Integrable F) (x : ℝ) :
    Integrable (removeCumulantDiagonal (radiusTime x/16) F) :=
  hf.sub ((compactDiagonalProfile4_integrable_mass (n := n) 1 (peeling x)).1.ofReal.const_mul _)

theorem observe_sub {F G : Data n} (hf : Integrable F) (hg : Integrable G) (x : ℝ) :
    observe (n := n) x F ≤ observe (n := n) x G +
      observe (n := n) x (fun z => F z-G z) := by
  let t := radiusTime x/16
  have he (z) : F z = G z + (F z-G z) := by abel
  have he' (z) : removeCumulantDiagonal t F z = removeCumulantDiagonal t G z +
      removeCumulantDiagonal t (fun w => F w-G w) z := by
    simp only [removeCumulantDiagonal,compactDiagonalProjection4,integral_sub hf hg]
    ring
  unfold observe
  split
  · have hh := scaledCumulantNorm_add_le (Real.exp_pos x) (4-2*(n:ℤ))
      (remove_i hg x) (remove_i (hf.sub hg) x)
    refine le_trans (le_of_eq ?_) hh
    exact congrArg (scaledCumulantNorm _ _) (funext he')
  · have hh := scaledCumulantNorm_add_le (Real.exp_pos x) (4-2*(n:ℤ)) hg (hf.sub hg)
    refine le_trans (le_of_eq ?_) hh
    exact congrArg (scaledCumulantNorm _ _) (funext he)

theorem DecayRate.change {C : ℝ} (h : DecayRate n C) (hC : 0 ≤ C)
    (hxy : x ≤ y) {F G : ℝ → Data n}
    (hf : Exact F x) (hg : Exact G x) (hi : Integrable (F y)) (hj : Integrable (G y)) :
    observe (n := n) y (F y) ≤ observe (n := n) y (G y) +
      C * rawCost (n := n) x (fun z => F x z - G x z) := by
  have hh := h hxy (hf.sub hg)
  have he := mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hxy)))
  exact (observe_sub (n := n) hi hj y).trans
    (add_le_add (le_refl _) (hh.trans (mul_le_mul_of_nonneg_right he
      (raw_nonneg (n := n) x _))))

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath

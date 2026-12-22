import Critical.TangentThirdSeries

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicMomentsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

variable {s : ℝ} {a₁ a₂ : I → ℝ} {F G : Ω → Op} {j k : I}
local notation "τ₃" => Tangent.Cubic.triple

open Shield.Method.Vary.Gauge.Shot

theorem short_symbol {δ : ℝ} (y : Contact Ω δ) :
    FreeSymbol (y.a.shortGreen y.s) (fun l => (shortAt y l:ℂ)) y.S := by
  refine ⟨y.positive,fun l => ?_,torusFourierMultiplier_norm_le _ _ _,fun l =>
    y.a.shortGreen_mode y.s l⟩
  rw [Complex.norm_real,Real.norm_of_nonneg (short_pos _ _).le]
  exact cutoffGreenSymbol_le_time (y.a.pos l)

theorem FourthOp.smul (h : FourthOp P F) (c : ℂ) : FourthOp P (fun z => c • F z) := by
  obtain ⟨m,hm,hf⟩ := h
  refine ⟨fun z => ‖c‖*m z,?_,fun z => (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _))⟩
  simp only [mul_pow]
  exact hm.const_mul _

theorem FourthOp.sub (h : FourthOp P F) (g : FourthOp P G) :
    FourthOp P (fun z => F z-G z) := by
  obtain ⟨m,hm,hf⟩ := h
  obtain ⟨n,hn,hg⟩ := g
  have ha (z) := (norm_nonneg _).trans (hf z)
  have hb (z) := (norm_nonneg _).trans (hg z)
  refine ⟨fun z => 2 * max (m z) (n z),?_,fun z =>
    (norm_sub_le _ _).trans ((add_le_add (hf z) (hg z)).trans (by
      dsimp only
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)))⟩
  have he (z) : (2 * max (m z) (n z))^4 = 2^4 * max (m z^4) (n z^4) := by
    rw [mul_pow]
    rcases le_total (m z) (n z) with he|he
    · rw [max_eq_right he,max_eq_right (pow_le_pow_left₀ (ha z) he _)]
    rw [max_eq_left he,max_eq_left (pow_le_pow_left₀ (hb z) he _)]
  simp_rw [he]
  exact (hm.sup hn).const_mul _

variable (W)

theorem free_fourth (γ : ℝ) : FourthOp P (freeNoise φ W i γ) := by
  have hh : FourthOp P (fun z => torusMultiplication (φ.sample W i.ε z)) :=
    ⟨fun z => 1+‖φ.sample W i.ε z‖,φ.integrable_one_add_sample_norm_pow W i.positive 4,
      fun z => (torusMultiplication_norm_le _).trans (le_add_of_nonneg_left zero_le_one)⟩
  exact hh.smul (γ:ℂ)

variable {φ}
theorem log_fourth (d : JetSplit φ) (γ : ℝ) : FourthOp P (logSource W i d γ) :=
  ((free_fourth d.up W i γ).smul (d.a:ℂ)).sub ((free_fourth d.down W i γ).smul (d.b:ℂ))

end Critical.Trajectory.FirstContact.Outer.Start

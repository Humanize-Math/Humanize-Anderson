import FixedMass.RoughIntegralMoments
import Critical.TangentStartHeat

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartIntegralTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Function
variable {p₀ : ℕ}

theorem integrate (Q : Measure UnitTorus) [IsFiniteMeasure Q]
    (F : Ω → UnitTorus → ℝ) (hF : Measurable (uncurry F)) (hF₀ : ∀ z x, 0 ≤ F z x)
    (hb : 0 ≤ B) (hbound : ∀ z, ∃ d : ℝ, ∀ x, F z x ≤ d) (hp : 0 < p₀)
    (hm : ∀ x, eLpNorm (fun z => F z x) p₀ μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun z => ∫ x, F z x ∂Q) p₀ μ ≤ ENNReal.ofReal (Q.real Set.univ * B) := by
  let G (n : ℕ) (z : Ω) (x : UnitTorus) := min (F z x) (n:ℝ)
  let Y (n : ℕ) (z : Ω) := ∫ x, G n z x ∂Q
  have hc n : Measurable (uncurry (G n)) := hF.min measurable_const
  have hi n : AEStronglyMeasurable (Y n) μ :=
    ((hc n).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hg n z x : 0 ≤ G n z x := le_min (hF₀ z x) (Nat.cast_nonneg _)
  have he (z) : Tendsto (fun n => Y n z) atTop (𝓝 (∫ x, F z x ∂Q)) := by
    obtain ⟨d,hd⟩ := hbound z
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with n hn
    exact integral_congr_ae (.of_forall fun x => (min_eq_left ((hd x).trans hn)).symm)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hi _ (.of_forall he)).trans
    ((liminf_le_liminf ?_).trans_eq (tendsto_const_nhds (x := ENNReal.ofReal
      (Q.real Set.univ * B))).liminf_eq)
  refine .of_forall fun n => eLpNorm_integral_le_of_uniform μ Q (G n) (hc n)
    (hg n) hb (.of_forall fun z x => min_le_right (F z x) (n:ℝ)) hp (fun x => ?_)
  refine (eLpNorm_mono (fun z => ?_)).trans (hm x)
  rw [Real.norm_of_nonneg (hg _ _ _),Real.norm_of_nonneg (hF₀ z x)]
  exact min_le_left _ _

theorem sq_power {E : Type*} [NormedAddCommGroup E] (Y : Ω → E) :
    eLpNorm (fun x => ‖Y x‖^2) p₀ μ = eLpNorm Y ((2*p₀:ℕ):ℝ≥0∞) μ ^ 2 := by
  have h := eLpNorm_norm_rpow («μ» := μ) (p := (p₀:ℝ≥0∞)) Y (show 0 < ((2:ℕ):ℝ) by norm_num)
  simpa only [Real.rpow_natCast,ENNReal.rpow_natCast,Nat.cast_mul,ENNReal.ofReal_natCast,
    mul_comm (p₀:ℝ≥0∞)] using h

theorem sq_lp {E : Type*} [NormedAddCommGroup E] {Y : Ω → E} (hb : 0 ≤ B) :
    eLpNorm (fun x => ‖Y x‖^2) p₀ μ ≤ ENNReal.ofReal (B^2) ↔
      eLpNorm Y ((2*p₀:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
  rw [sq_power,ENNReal.ofReal_pow hb]
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_iff (by norm_num)

end Critical.Trajectory.FirstContact.Outer.Start

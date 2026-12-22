import Critical.ClockCutDeriv
import Critical.ClockWickAnchor

/-! The external quarter-time factors pay for all inverse heat tests. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





namespace FourPoint
open Quadrature

def shade (G : KineticMatrix) (x : ℝ) (p : Frequencies) :=
  gauss G (radiusTime x) (1/4) p.1 * gauss G (radiusTime x) (1/4) p.2

def weight (G : KineticMatrix) (x : ℝ) (k : I → Frequencies) :=
  ∏ i, shade G x (k i)

variable {G : KineticMatrix}

theorem shade_pos (G : KineticMatrix) (x : ℝ) (p : Frequencies) :
    0 < shade G x p := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem weight_pos (G : KineticMatrix) (x : ℝ) (k : I → Frequencies) :
    0 < weight G x k := Finset.prod_pos fun _ _ => shade_pos _ _ _

theorem shade_read (hG : matrixCube G (1/8)) (k : Frequencies) (x : ℝ) (p : Pair) :
    shade G x k * ‖read x k p‖ ≤ 1 := by
  have he (m : Grid 4) : torusHeatSymbol 1 (radiusTime x/16) m =
      (Real.exp (-(radiusTime x/16) * squareSum (periodicFrequency 1 m)) : ℂ) := by
    rw [torusHeatSymbol,Complex.ofReal_exp]
    push_cast
    rw [neg_mul]
  simp only [shade,gauss,read,he,norm_mul,Complex.norm_conj,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    norm_unitTorusOperatorModeFn,mul_one,← Real.exp_add,← Real.exp_neg,Real.exp_le_one_iff,arg]
  have hu (m : Grid 4) :=
    mul_le_mul_of_nonneg_left (hG.elliptic (periodicFrequency 1 m)).1 (Mass.pos x).le
  linarith only [hu k.1,hu k.2,
    mul_nonneg (Mass.pos x).le (show 0 ≤ squareSum (periodicFrequency 1 k.1) by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _),
    mul_nonneg (Mass.pos x).le (show 0 ≤ squareSum (periodicFrequency 1 k.2) by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem weight_read (hG : matrixCube G (1/8)) (k : I → Frequencies) (x : ℝ) (z : Ends I) :
    weight G x k * ‖test x k z‖ ≤ 1 := by
  rw [weight,test,norm_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_le_one (fun _ _ => mul_nonneg (shade_pos _ _ _).le (norm_nonneg _))
    (fun _ _ => shade_read hG _ _ _)

theorem test_bound (hG : matrixCube G (1/8)) (k : I → Frequencies)
    {F : Ends I → ℂ} (h : Continuous F) :
    weight G x k * ‖∫ z, test x k z * F z‖ ≤ ∫ z, ‖F z‖ := by
  letI : BorelSpace (Ends I) := ends_borel
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (weight_pos G x k).le).trans
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    (h.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  apply Filter.Eventually.of_forall
  intro z
  change weight G x k * ‖test x k z * F z‖ ≤ ‖F z‖
  rw [norm_mul,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_read hG _ _ _)

theorem tensor_bound (hG : matrixCube G (1/8)) (hi : Inputs V D a x) (μ : Measure Z)
    [IsProbabilityMeasure μ] {n : ℕ} (k : Fin n → Frequencies) :
    weight G x k * ‖uvOrderedCumulant μ (fun i => sample V (k i))‖ ≤ loadAt μ V n x := by
  rw [tested_cumulant hi]
  exact test_bound hG k (hi.tensor_cont μ)

theorem tensor_jump (hG : matrixCube G (1/8)) (hi : Inputs V D a x)
    {V' D' : Z → UnitTorusOperator} (hj : Inputs V' D' a x) (μ : Measure Z)
    [IsProbabilityMeasure μ] {n : ℕ} (k : Fin n → Frequencies) :
    weight G x k * ‖uvOrderedCumulant μ (fun i => sample V (k i)) -
      uvOrderedCumulant μ (fun i => sample V' (k i))‖ ≤ rangeAt μ V V' n x := by
  rw [tested_cumulant hi,tested_cumulant hj,← integral_sub (test_int hi μ k) (test_int hj μ k)]
  simp_rw [← mul_sub]
  exact test_bound hG k ((hi.tensor_cont μ).sub (hj.tensor_cont μ))

end FourPoint
end Critical.TwoLoop.Physical.Character


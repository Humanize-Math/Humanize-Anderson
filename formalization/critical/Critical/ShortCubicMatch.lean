import Critical.ShortCubicOutput

/-! Identification with the ordered short-test density, including
the normalization on the enlarged torus. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000


local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}




open ShortAt ShortAt.Ordered
variable (z : Record.Box) (x t : ℝ)


open HeatVectors

theorem sum_eq (p : Vertices) (s : Pair) :
    sumPattern x p s = (sixWeight (Real.exp x) s (perm₃ p) : ℂ) := by
  have he (u v : UnitTorus) : wick x u v = (endWeight (Real.exp x) v u:ℂ) := wick_swap x u v
  have hp : perm₃ p = ((atEnd p 0,atEnd p 1),atEnd p 2) := rfl
  simp only [sumPattern,six,pattern,leaves,Finset.prod_singleton,he,sixWeight,hp,atEnd,
    assignment,pairWeight,slotProd,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem main_match (p : Vertices) :
    output (HeatVectors.a z) x x p = Ordered.main x z p := by
  rw [green_output,Ordered.main,Complex.ofReal_mul,leadingDensity,← integral_complex_ofReal]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall (sum_eq x p)))

theorem mass :
    (∫ p, ‖output (HeatVectors.a z) x x p‖) ≤ 6 * scaling 3 x := by
  have hi := Ordered.triple.integral_comp'
    (fun p => |leadingDensity (Real.exp_pos x) z p|)
  simp only [main_match,Ordered.main,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (sq_nonneg (Real.exp x)),integral_const_mul]
  rw [hi,mul_comm]
  exact mul_le_mul_of_nonneg_right (Green.leading_mass (Real.exp_pos x) z) (sq_nonneg _)

end Critical.Shield.Alarm.Mass.Force.Mean.Tree

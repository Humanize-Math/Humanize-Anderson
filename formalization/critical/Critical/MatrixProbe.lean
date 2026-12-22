import Critical.SignSeries
import Critical.ProbeCoefficients

/-! A concrete auxiliary probability space for §12. No lower or upper
moment bound is imposed on the physical law. -/
noncomputable section
namespace Critical.MatrixProbe
open PAM4D FixedMass MeasureTheory Filter Topology ProbeCoefficients SignMatrix
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

abbrev Space := Sign.Space Row × Sign.Space Col
def law : ProbabilityMeasure Space := ⟨joint (signs Row) (signs Col),inferInstance⟩

def q : Fourier → Space → ℝ := test (signs Row) (signs Col) entry

theorem measurable : Measurable (Function.uncurry q) :=
  test_meas _ _ _ summable_norm

theorem linear (z : Space) : ∃ f : Fourier →L[ℝ] ℝ, ∀ x, q x z = f x :=
  SignMatrix.linear _ _ _ summable_norm z

/-- Operator-independent test moments on the full ambient space. -/
theorem moments (x : Fourier) : ProbeMoments (law : Measure Space) (q x) ‖to94 x‖ 9 :=
  SignMatrix.moments (signs Row) (signs Col) (fun p => entry p x)
    (summable_eval _ summable_norm x) (dominates x)

def left (z : Space) (k : Grid 4) : ℂ :=
  ⟨Sign.sign (k,false) z.1, Sign.sign (k,true) z.1⟩
def right (z : Space) (k : Grid 4) : ℂ := ↑(Sign.sign k z.2)

private def layout : Mode × Bool ≃ Row × Col where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem paired (x : Fourier) (z : Space) :
    q x z = ∑' k : Mode, ((entry ((k.1,true),k.2) x * Sign.sign (k.1,true) z.1 * Sign.sign k.2 z.2)
      + (entry ((k.1,false),k.2) x * Sign.sign (k.1,false) z.1 * Sign.sign k.2 z.2)) := by
  let f (p : Row × Col) := entry p x * Sign.sign p.1 z.1 * Sign.sign p.2 z.2
  have hs : Summable f := by
    refine Summable.of_norm_bounded _ (summable_eval _ summable_norm x) fun p => ?_
    simp only [f,Real.norm_eq_abs,abs_mul,Sign.abs_sign,mul_one,le_refl]
  have hl : Summable (fun p => f (layout p)) := layout.summable_iff.mpr hs
  change (∑' p, f p) = _
  rw [← layout.tsum_eq f, hl.tsum_prod]
  exact tsum_congr fun k => by rw [tsum_fintype,Fintype.sum_bool]; rfl

end Critical.MatrixProbe

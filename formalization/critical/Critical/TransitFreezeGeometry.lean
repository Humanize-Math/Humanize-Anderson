import Critical.TransitFreezeBoxes

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance transitFreezeGeometryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (b : Sample (Space Ω))

theorem shifted_geometry {ε : ℝ} (he : Freeze.Tolerance (10*s.δ) ε)
    {H : KineticMatrix} (hH : matrixCube H (1/8)) (hc : ∀ i j, |G i j - H i j| ≤ ε) (fit : Fits s N n m.width.B)
    (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Space Ω) :
    let a := matrixHeat G hG
    ((m.rule W r a n).flow r hn b).Geometry b ω (matrixHeat H hH) := by
  intro a
  exact Frozen.Basic.shifted m r hG hn b (m.rule W r a n) (m.input W r n)
    (fun _ _ => rfl) hH (fun _ ht => (Freeze.corr_sharp hG hH ht he.positive.le hc).trans
      (div_le_div_of_nonneg_right he.budget ht.le)) fit hg hv ω

end Method
end Critical.Shield

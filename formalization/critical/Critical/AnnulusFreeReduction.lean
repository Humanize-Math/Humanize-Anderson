import Critical.AnnulusFreeDisjoint
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! The two old windows used in the covariance estimate can be projected
onto open balls with radii one third of the separation of their centers.
This includes the diagonal, where the two balls are empty. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass Finset Metric
open scoped ENNReal FixedMass
local instance whirlReductionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {a : ℝ} {x y : UnitTorus}

def shortProjection (r : Regions UnitTorus μ) (x y : UnitTorus) (X : Ω → ℝ) :=
  μ[X | r.info (ball x (dist x y/3))]

variable [IsProbabilityMeasure μ]

theorem Factorized.project (r : Regions UnitTorus μ) (hs : ∀ U, r.info U ≤ m)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hc : ∫ z, X z ∂μ = 0)
    (h : rms μ (X-shortProjection r x y X)*rms μ Y +
      rms μ (shortProjection r x y X)*rms μ (Y-shortProjection r y x Y) ≤ a) :
    Factorized μ X Y a := by
  refine ⟨shortProjection r x y X,shortProjection r y x Y,hx.condExp,hy.condExp,?_,?_,h⟩
  · have hd : Disjoint (ball x (dist x y/3)) (ball y (dist y x/3)) := by
      apply ball_disjoint_ball
      rw [dist_comm y x]; linarith [dist_nonneg (x:=x) (y:=y)]
    have hm : Measurable[r.info (ball x (dist x y/3))] (shortProjection r x y X) :=
      stronglyMeasurable_condExp.measurable
    have hn : Measurable[r.info (ball y (dist y x/3))] (shortProjection r y x Y) :=
      stronglyMeasurable_condExp.measurable
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro U V hu hv
    exact r.sep hd _ _ (hu.preimage hm) (hv.preimage hn)
  · unfold shortProjection
    exact (integral_condExp (hs _)).trans hc

end Critical.Tangent.FreeSum

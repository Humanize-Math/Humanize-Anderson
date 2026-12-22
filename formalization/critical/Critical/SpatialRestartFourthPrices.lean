import Critical.SpatialDynamic

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {β : ℝ}

/-- Only the spatial averages of the fourth powers of prices are
needed at distances of k layers below the top. -/
def Prices (o : Optic Z β) (t : ℝ) (n k : ℕ) (p : ℕ → UnitTorus → ℝ) (K : ℝ) :=
  ∀ j < n, k < j → ∃ q : UnitTorus → ℝ, Integrable q ν ∧
    (∀ x, p j x ^ 4 ≤ q x) ∧ ∀ y, (∫ x, q x * window (slope o t (j-k)) x y) ≤
      K*(stepRadius t (j-k))^4


end Critical.Shield.Spatial.Quartic

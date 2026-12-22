import Critical.TransitArcLegJensen

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m m' : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → ℂ} {Y : α × α → ℂ} {p : ℕ} {a r : ℝ}


theorem difference (h : Bound μ p X r) (hp : p ≠ 0) (hm : m ≤ m₀) :
    Bound (law μ hm) p (fun z => X z.1 - X z.2) (2*r) := by
  rw [two_mul]
  exact (h.lift _ (first μ hm)).sub (h.lift _ (second μ hm)) hp

theorem enlarge (hu : m ≤ m') (hv : m' ≤ m₀)
    (h : Bound (law μ hm) p (fun z => X z.1 - X z.2) r)
    (hp : p ≠ 0) (hi : Integrable X μ) :
    Bound (law μ hv) p (fun z => X z.1 - X z.2) (2*r) := by
  have he := difference (residual_complex h hp hi) hp hv
  have hs : Measurable[m'] (μ[X | m]) := (stronglyMeasurable_condExp.mono hu).measurable
  have ha : (fun z : α × α => X z.1 - (μ[X | m]) z.1 - (X z.2 - (μ[X | m]) z.2)) =ᵐ[law μ hv]
      fun z => X z.1 - X z.2 := by
    filter_upwards [same μ hv hs] with z hz
    rw [hz,sub_sub_sub_cancel_right]
  exact he.major (he.measured.congr ha) (ha.mono fun _ hx => (congrArg norm hx).ge)

end Critical.Tangent.Even.Pieces.Twin

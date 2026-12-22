import PaperAlignment.BoundedTransfer
import Critical.Assembly

noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical.Paper.BL
local instance paperBLChangeFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {K : Type*} [TopologicalSpace K]
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    (S : Scheme Cutoff K (ScaledLP Z))
    (e : ScaledLP Z ≃ₜ Law) (e' : Laws Z ≃ₜ Law)
    {u : ℝ} {U : Type*} [MeasurableSpace U] {Q : ProbabilityMeasure U}

theorem eval_equiv (y : ScaledLP Z) : homeo (asLP.symm y) = ScaledLP.homeo y := by
  change ScaledLP.homeo (asLP (asLP.symm y)) = _
  rw [Equiv.apply_symm_apply]

def changeEstimates (he : ∀ y, e' (asLP.symm y) = e y)
    (hc : BLControl e') (h : LocalEstimates φ W e S u Q) :
    LocalEstimates φ W e' (scheme S) u Q where
  cutoff := h.cutoff
  law := fun i c => (he (S.law i c)).trans (h.law i c)
  width := h.width
  metric := hc
  approximation := approximation S h.approximation
  compare := comparison S h.compare
  probes := {
    q := h.probes.q
    measurable := h.probes.measurable
    constant := h.probes.constant
    large := h.probes.large
    moments := by
      intro i a
      simp only [Scheme.displaced,scheme,he]
      exact h.probes.moments i a
    reaches := by
      simp only [Scheme.displaced,scheme,he]
      exact h.probes.reaches }
  rate := h.rate
  positive := h.positive
  error := h.error
  modified := by
    simp only [Scheme.ModifiedTests,scheme,he]
    exact h.modified
  observable := {
    J := h.observable.J
    continuous := h.observable.continuous
    bound := h.observable.bound
    lip := h.observable.lip
    accuracy := by
      simp only [scheme,he]
      exact h.observable.accuracy }

end Critical.Paper.BL

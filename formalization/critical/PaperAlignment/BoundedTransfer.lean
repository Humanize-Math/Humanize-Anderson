import PaperAlignment.BoundedMetric
import Critical.Intervals

/-! Transport the two finite-scale estimates with their original constants. -/
noncomputable section
namespace Critical.Paper.BL
open MeasureTheory Filter Topology Scheme
open scoped NNReal
set_option maxHeartbeats 620000

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace.SeparableSpace Z] {I K : Type*}
  (S : Scheme I K (ScaledLP Z))

def scheme : Scheme I K (Laws Z) where
  cutoff := S.cutoff
  law i c := asLP.symm (S.law i c)
  base := S.base
  width := S.width
  width_pos := S.width_pos
  data := S.data
  coarse j k := asLP.symm (S.coarse j k)
  mass := S.mass
  error := S.error
  drift := S.drift

theorem price (x y : ScaledLP Z) : dist (asLP.symm x) (asLP.symm y) ≤ dist x y :=
  le_lp (ScaledLP.homeo x) (ScaledLP.homeo y)

variable [TopologicalSpace K]

theorem approximation (h : S.IntervalApproximation) : (scheme S).IntervalApproximation := by
  refine ⟨fun j => fromLP.continuous.comp (h.coarse_cont j),
    h.mass_cont,h.small,h.small_drift,?_⟩
  intro i a m hi ha
  obtain ⟨C,η,c,cm,hC,hη,hc,hcm,hs⟩ := h.strips i a m hi ha
  refine ⟨C,η,c,cm,hC,hη,hc,hcm,?_⟩
  filter_upwards [hs] with j ⟨h₁,h₂,h₃⟩
  refine ⟨h₁,h₂,?_⟩
  filter_upwards [h₃] with n ⟨k,hk,z,V,hz,hz',hv,hv',hd,ht⟩
  exact ⟨k,hk,asLP.symm ∘ z,V,congrArg asLP.symm hz,congrArg asLP.symm hz',
    hv,hv',fun t h₁ h₂ => (price _ _).trans (hd t h₁ h₂),ht⟩

theorem comparison {L y : I → ℝ} {u : ℝ} (h : S.IntervalComparison L y u) :
    (scheme S).IntervalComparison L y u := by
  obtain ⟨hL,hy,D,hd⟩ := h
  refine ⟨hL,hy,D,?_⟩
  intro i i' a a' m m' hi hi' ha ha'
  obtain ⟨C,η,ρ,κ,c,hC,hη,hη',hρ,hκ,hc,hs⟩ := hd i i' a a' m m' hi hi' ha ha'
  refine ⟨C,η,ρ,κ,c,hC,hη,hη',hρ,hκ,hc,?_⟩
  filter_upwards [hs] with j h₀
  filter_upwards [h₀] with n hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
  exact ⟨h₁,h₂,h₃,h₄.fast,h₄.mass,fun h => (price _ _).trans (h₄.law h)⟩

end Critical.Paper.BL

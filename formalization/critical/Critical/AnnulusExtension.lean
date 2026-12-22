import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

noncomputable section
namespace Critical.Tangent.Cylindrical
open Set Filter Topology MeasureTheory
open scoped NNReal
set_option maxHeartbeats 230000




variable {E F ι : Type*} [PseudoMetricSpace E] [MetricSpace F] [CompleteSpace F]
    {l : Filter ι} [l.NeBot] {f : ι → E → F} {K : ℝ} {S : Set E}

/-- A common Lipschitz bound extends pointwise limits from a dense set.
This is used for directions and, separately, for matrix coefficients. -/
theorem extend_limits (hk : 0 ≤ K) (h : ∀ᶠ i in l, ∀ x y, dist (f i x) (f i y) ≤ K * dist x y)
    (hs : Dense S) (ht : ∀ y ∈ S, ∃ d, Tendsto (fun i => f i y) l (𝓝 d)) (x : E) :
    ∃ d, Tendsto (fun i => f i x) l (𝓝 d) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hs x) (ε/4/(K+1)) (by positivity)
  obtain ⟨d,hd⟩ := ht y hy
  have hh : K * dist x y < ε/4 := by
    rw [lt_div_iff₀ (by positivity : 0 < K+1)] at hxy
    nlinarith only [hxy,dist_nonneg (x:=x) (y:=y)]
  refine ⟨Metric.ball d (ε/2),?_,?_⟩
  · rw [Filter.mem_map]
    change ∀ᶠ i in l, dist (f i x) d < ε/2
    filter_upwards [h,Metric.tendsto_nhds.mp hd (ε/4) (by positivity)] with i hi hi'
    exact (dist_triangle _ (f i y) _).trans_lt (by linarith only [hi x y,hh,hi'])
  intro u hu v hv
  rw [Metric.mem_ball] at hu hv
  exact (dist_triangle u d v).trans_lt (by rw [dist_comm d v];linarith)

omit [CompleteSpace F] in
theorem limit_gap {x y : E} {u v : F}
    (h : ∀ᶠ i in l, dist (f i x) (f i y) ≤ K*dist x y)
    (hx : Tendsto (fun i => f i x) l (𝓝 u)) (hy : Tendsto (fun i => f i y) l (𝓝 v)) :
    dist u v ≤ K*dist x y :=
  le_of_tendsto (hx.dist hy) h

end Critical.Tangent.Cylindrical

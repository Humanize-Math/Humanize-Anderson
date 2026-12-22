import Critical.AnnulusAtlasSample

/-! Coordinate recovery from arbitrarily small spatial and level projections. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasApproxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 70000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))



namespace Raw

def scale (i : ℕ) := (1/2:ℝ)^i
theorem scale_pos (i : ℕ) : 0 < scale i := by unfold scale;positivity

def coefficient (i : ℕ) (u : RealTorusL2) := entry i u / scale i
def partialSum (l : ℕ) (u : RealTorusL2) :=
  ∑ i ∈ Finset.range l, coefficient i u • axis i

theorem coefficient_cont (i : ℕ) : Continuous (coefficient i) :=
  (entry i).continuous.div_const _

theorem partial_cont (l : ℕ) : Continuous (partialSum l) :=
  continuous_finset_sum _ (fun i _ => (coefficient_cont i).smul continuous_const)

theorem partial_limit (u : RealTorusL2) : Tendsto (fun l => partialSum l u) atTop (𝓝 u) := by
  have he (i) : coefficient i u • axis i = basis.repr u i • basis i := by
    change (entry i u / scale i) • (scale i • basis i) = _
    rw [smul_smul,div_mul_cancel₀ _ (scale_pos i).ne',HilbertBasis.repr_apply_apply]
    rfl
  simp only [partialSum,he]
  exact (basis.hasSum_repr u).tendsto_sum_nat

theorem selection :
    ∃ a : ℕ → RealTorusL2 → ℕ, (∀ l, Measurable (a l)) ∧
      ∀ l u, ‖partialSum (a l u) u - u‖ ≤ (1/2:ℝ)^l := by
  classical
  let p (l : ℕ) (u : RealTorusL2) (i : ℕ) := ‖partialSum i u - u‖ < (1/2:ℝ)^l
  have hp (l) (u) : ∃ i, p l u i := by
    have hh := Metric.tendsto_nhds.mp (partial_limit u) ((1/2:ℝ)^l) (by positivity)
    simp only [dist_eq_norm] at hh
    exact hh.exists
  refine ⟨fun l u => Nat.find (hp l u),fun l =>
    measurable_find (hp l) (fun i => measurableSet_lt ((partial_cont i).sub
      continuous_id).norm.measurable measurable_const),?_⟩
  intro l u
  exact (Nat.find_spec (hp l u) : ‖_ - _‖ < _).le

def recoverSum (l : ℕ) (u x : RealTorusL2) :=
  ∑ i ∈ Finset.range l, coefficient i u * entry i x

def recover (u x : RealTorusL2) := limUnder atTop
  (fun l => recoverSum (selection.choose l u) u x)

private theorem recover_meas_part {a : RealTorusL2 → ℕ} (ha : Measurable a) :
    Measurable (fun p : RealTorusL2 × RealTorusL2 => recoverSum (a p.1) p.1 p.2) := by
  have h : Measurable (fun q : (RealTorusL2 × RealTorusL2) × ℕ =>
      recoverSum q.2 q.1.1 q.1.2) := by
    refine measurable_from_prod_countable fun j => ?_
    exact Finset.measurable_sum (Finset.range j) (f:=fun i (p : RealTorusL2 × RealTorusL2) =>
      coefficient i p.1 * entry i p.2) fun i _ =>
      ((coefficient_cont i).measurable.comp measurable_fst).mul
        ((entry i).continuous.measurable.comp measurable_snd)
  have ht := h.comp (measurable_id.prodMk (ha.comp measurable_fst))
  simpa only [Function.comp_def,id_eq] using ht

private theorem meas_limit {Z : Type} [MeasurableSpace Z] (g : ℕ → Z → ℝ)
    (hg : ∀ i, Measurable (g i)) :
    Measurable (fun z => limUnder atTop (fun i => g i z)) :=
  (StronglyMeasurable.limUnder (l:=atTop) (f:=g)
    (fun l => (hg l).stronglyMeasurable)).measurable

theorem recover_measurable : Measurable (Function.uncurry recover) := by
  let g (l : ℕ) (p : RealTorusL2 × RealTorusL2) := recoverSum (selection.choose l p.1) p.1 p.2
  have hm (l : ℕ) : Measurable (g l) :=
    recover_meas_part (a:=selection.choose l) (selection.choose_spec.1 l)
  exact meas_limit g hm

end Raw
end Critical.Tangent.Cylindrical


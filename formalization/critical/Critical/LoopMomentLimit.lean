import Critical.LoopWickSeries

/-! Simultaneous frequency truncation in the first two moments.
In particular a tail bound for every large finite box suffices. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}

theorem square_exhaustion :
    Tendsto (fun s : Finset I => s ×ˢ s) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (t.image Prod.fst ∪ t.image Prod.snd)] with s h
  intro x hx
  exact Finset.mem_product.mpr ⟨h (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
    h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩

def meanPoly (p : TwoLoop.Endpoint) (Q : KineticMatrix) (c : ℝ) (s : Finset I) :=
  p.microscopicSquare*(p.q*(∑ k ∈ s, secondTerm φ W i Q p.microscopicSquare k) - (c-1))

def variancePoly (p : TwoLoop.Endpoint) (Q : KineticMatrix) (c : ℝ) (s : Finset I) :=
  p.q + p.q^2*(∑ j ∈ s ×ˢ s, fourthTerm φ W i Q p.microscopicSquare j)
    - 4*p.q*greenAt Q p.microscopicSquare 0*(c-1)

theorem moment_limits (hn : 4096 ≤ N) (hx : 8*φ.radius ≤ N) (hl : N ≤ p.L)
    (hw : Window N (Real.exp (p.run.time 0 + p.L)))
    (hi : i.ε = Real.exp (-p.L)) (hQ : matrixCube Q (2/Real.sqrt N)) (c : ℝ) :
    Tendsto (meanPoly φ W i p Q c) atTop
      (𝓝 (p.microscopicSquare * lower_scalar φ p Q c)) ∧
    Tendsto (variancePoly φ W i p Q c) atTop
      (𝓝 (p.q+p.q^2*contraction φ p Q+
        4*p.q*(1-Real.exp (-p.microscopicSquare))*lower_scalar φ p Q c)) := by
  obtain ⟨h,hz⟩ := wick_series φ i hn hx hl hw hi hQ
  constructor
  · unfold meanPoly
    rw [second_eq]
    have hs := h.hasSum
    rw [hi] at hs ⊢
    exact ((hs.const_mul p.q).sub_const (c-1)).const_mul _
  have hs := (fourth_sum φ W i h hz).summable.hasSum
  rw [← cubic_identity φ W i p c hi rfl h hz]
  exact ((hs.comp square_exhaustion).const_mul _ |>.const_add p.q).sub_const _

end Critical.Trajectory.FirstContact.Outer

import PaperAlignment.VaryLayerInputs
import PaperAlignment.VaryEndpointNoise
import PaperAlignment.VaryEndpointScore
import PaperAlignment.ShapeCanonical
import Critical.CountableNoise

/-! Any nonzero weak limit along the moving-matrix window is also the
limit at every positive Sobolev order, in the common Fourier coordinates.
In particular the canonical mass parametrization changes no order. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes Bands
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u t m : ℝ} {ν : Law} {x : ℕ → Frame} {c : ℕ → ℝ}
open Trajectory.Chart Shield.Method.Vary.MatrixStart
set_option maxRecDepth 3500

theorem positive_orders_countable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < score ν)
    (ht : 0 < t) :
    Tendsto (fun n => orderLaw t ((x n).law φ W (c n))) atTop (𝓝 (orderLaw t ν)) := by
  have ha : 0 < Single.alpha := by norm_num [Single.alpha]
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨w,ε,hw₁,hw₂,hε,htest⟩ := meter_probe hν hpos
  have hb : Tendsto Single.beta atTop (𝓝 0) := by
    simpa [Single.beta] using Single.b_zero.div_const 1000000000
  obtain ⟨j,⟨p,hp⟩,hj,hβ⟩ := ((Single.tested φ W).and
    ((hb.eventually (gt_mem_nhds (show (0:ℝ) < 2*t*(Single.alpha/64)/48 by positivity))).and
      (hb.eventually (ge_mem_nhds (half_pos ha))))).exists
  have h := hp.matrix_inputs hT hw
  obtain ⟨bounds⟩ := h.layers hw hw₁ hw₂ hε htest ha p.upper p.tiny hT
    (t:=t) (show 4*(12*Single.beta j) < 2*t*(Single.alpha/64) by linarith only [hj]) hβ
  exact bounds.orders ht (last hw) (fun n => (x n).has_order φ W (c n) ht) hν

theorem positive_orders
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < score ν)
    (ht : 0 < t) :
    Tendsto (fun n => orderLaw t ((x n).law φ W (c n))) atTop (𝓝 (orderLaw t ν)) := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  simp_rw [Frame.law_eq_of_whiteNoiseLaw φ W V] at hν ⊢
  exact positive_orders_countable hw hν hpos ht

theorem Limit.orders_of_positive {ρ : ℝ → Law} (h : Limit φ W u ρ)
    (hp : ∀ s, 0 < score (ρ s)) : AllOrders φ W u ρ := by
  refine ⟨h,?_⟩
  intro p c m hw hm t ht
  exact positive_orders hw (h.moving hw hm) (hp m) ht

theorem Limit.all_orders (h : Limit φ W u (Shape.laws φ W u)) :
    AllOrders φ W u (Shape.laws φ W u) :=
  h.orders_of_positive (family_positive (Shape.family φ W u))

end Critical.VaryEndpoint

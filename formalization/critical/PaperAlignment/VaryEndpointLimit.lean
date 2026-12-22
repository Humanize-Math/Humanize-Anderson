import PaperAlignment.VaryEndpointWindow
import Critical.CommonSample

/-! A sequence formulation of moving-matrix convergence at fixed
mollifier. The escape statement uses the detector itself, so no change
of probability space is needed for comparisons of finite laws. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (ν : ℝ → Law)

structure Limit : Prop where
  moving {p : ℕ → Frame} {c : ℕ → ℝ} {m : ℝ}
    (hw : Window atTop u (fun n => (p n).i) (fun n => (p n).G))
    (hm : Tendsto (fun n => (c n - (p n).referenceMass φ W) / (p n).i.width) atTop (𝓝 m)) :
      Tendsto (fun n => (p n).law φ W (c n)) atTop (𝓝 (ν m))
  escape {p : ℕ → Frame} {c : ℕ → ℝ}
    (hw : Window atTop u (fun n => (p n).i) (fun n => (p n).G))
    (hm : Tendsto (fun n => |(c n - (p n).referenceMass φ W) / (p n).i.width|) atTop atTop) :
      Tendsto (fun n => score ((p n).law φ W (c n))) atTop (𝓝 0)

structure AllOrders : Prop extends Limit φ W u ν where
  orders {p : ℕ → Frame} {c : ℕ → ℝ} {m : ℝ}
    (hw : Window atTop u (fun n => (p n).i) (fun n => (p n).G))
    (hm : Tendsto (fun n => (c n - (p n).referenceMass φ W) / (p n).i.width) atTop (𝓝 m)) :
      ∀ t : ℝ, 0 < t →
        Tendsto (fun n => orderLaw t ((p n).law φ W (c n))) atTop (𝓝 (orderLaw t (ν m)))

end Critical.VaryEndpoint

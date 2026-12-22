import PaperAlignment.WaveRecords
import PaperAlignment.ShapeConclusion

/-! No accuracy assumption on the approach of physical cutoff laws to their
limit. The exponential comparison is obtained on actual dyadic records. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

open Single Shield



open Waves

def RecordedClose (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (j : ℕ) (μ : Law) : Prop :=
  ∃ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) ∧ Tendsto a atTop (𝓝 x) ∧
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, lossPrice j k * Paper.BL.ld μ
      ((q.Mark (i n) (a n) k).law φ (Seed.copy W 0)) ≤ 1/scale k

theorem limiting_records [StandardBorelSpace Ω] [Nonempty Ω]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ j in atTop, ∀ u : ℝ, ∃ (q : Chart) (p : q.FixedObservations φ W u alpha),
      p.d.s.b = b j ∧ p.d.s.β = Single.beta j ∧ p.d.s.ι = iota j ∧
      p.d.s.n = 25001 ∧ p.Controlled ∧
      ∀ m : ℝ, q.RecordedClose φ W u j (Shape.laws φ W u m) := by
  have ha : 0 < alpha := by unfold alpha; norm_num
  filter_upwards [prescribed_controlled φ W,
    loss_transfer (by positivity : 0 < alpha/4)] with j hj ht u
  obtain ⟨q,p,hb,hβ,hi,hn,hp⟩ := hj u
  refine ⟨q,p,hb,hβ,hi,hn,hp,?_⟩
  intro m
  obtain ⟨i,a,x,hi,hx,h⟩ := p.exponential_records (Shape.family φ W u).windowLimit ha m
  refine ⟨i,a,x,hi,hx,?_⟩
  filter_upwards [h,ht] with k hk hc
  filter_upwards [hk] with n hh
  exact hc _ _ hh

end Trajectory.Chart
end Critical

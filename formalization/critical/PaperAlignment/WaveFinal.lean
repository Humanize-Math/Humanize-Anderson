import PaperAlignment.WaveRowShift
import PaperAlignment.SingleWaveRead

/-! The only input here is a bound on the deterministic clock of the
identity measurement on finite records. All tests are fixed in advance. -/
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

open Method

namespace WaveRow
open Reset Reset.Comparison
variable {j : ℕ} (a : WaveRow φ W j u)

theorem compared : a.Compared := by
  intro i b x hi hb
  have hh := a.q.wave_read φ W u a.p.d a.s a.m a.hb a.hβ a.hi a.hn
    a.p.comparison.single (a.q.genuine φ W u a.p.continuation) a.ha
    (a.p.ranges.available a.s a.m a.ha.basis) i b x hi hb
  filter_upwards [hh] with k hk
  filter_upwards [hk] with n hn
  intro w
  obtain ⟨K,hK,hρ,hread⟩ := hn w.r w.h w.ht w.hp w.hd w.w w.hw
  exact ⟨K,hK,hρ,hread w.v w.hv⟩

theorem calibrated_rate [StandardBorelSpace Ω] [Nonempty Ω]
    {t : ℝ} (ht : a.Calibrated t) (z : ℝ) :
    ThetaRate (Shape.laws φ W u z) (Waves.theta j) t :=
  a.rate_of_compared a.compared ht z

end WaveRow
end Trajectory.Chart

namespace Shape
open Trajectory.Chart Single
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

def InteriorClocks (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) : Prop :=
  ∀ t : ℝ, ∀ᶠ j in atTop, ∃ a : WaveRow φ W j (t-correction φ), a.Calibrated t

theorem InteriorClocks.accurate (h : InteriorClocks φ W) (t z : ℝ) :
    Waves.Accurate (criticalLaw φ W t z) t := by
  filter_upwards [h t] with j hj
  obtain ⟨a,ha⟩ := hj
  exact a.calibrated_rate ha z

theorem InteriorClocks.recovers (h : InteriorClocks φ W) :
    KernelRecovers (criticalLaw φ W) (decoder φ W) :=
  recover_both h.accurate

theorem InteriorClocks.separated (h : InteriorClocks φ W) {u v : ℝ} (hu : u ≠ v) (m n : ℝ) :
    (laws φ W u m : Measure Fourier) ⟂ₘ (laws φ W v n : Measure Fourier) :=
  different_u h.accurate hu m n

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem InteriorClocks.of_shift
    (h : ∀ t : ℝ, ∀ᶠ j in atTop, ∃ a : WaveRow φ W j (t-correction φ), a.Shifted t) :
    InteriorClocks φ W := by
  intro t
  filter_upwards [h t] with j hj
  obtain ⟨a,ha⟩ := hj
  exact ⟨a,a.calibrated_of_shifted ha⟩

theorem InteriorClocks.noise_transfer {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (h : InteriorClocks φ W) (t z : ℝ) :
    Waves.Accurate (criticalLaw φ V t z) t := by
  rw [same_shape φ V W]
  exact h.accurate t z

end Shape
end Critical

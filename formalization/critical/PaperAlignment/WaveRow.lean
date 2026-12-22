import PaperAlignment.WaveSafety
import PaperAlignment.WaveMeasured
import PaperAlignment.WaveLimiting

/-! A realized row of the coupling measurements, including all the
screening hypotheses and the identity measuring matrix. -/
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
structure WaveRow (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (u : ℝ) where
  q : Chart
  p : q.FixedObservations φ W u alpha
  s : Seed.Plan p.d.s.β
  m : Method s.setup
  g : Alarm.Family m
  J : ℝ
  A : ℝ
  two : q.L = 2
  survey : ∃ (r : Contact.Rates) (e : Method.TailRange) (H : ℝ),
    Tilt.Data W φ m q.L p.B J A r e H
  hb : p.d.s.b = b j
  hβ : p.d.s.β = Single.beta j
  hi : p.d.s.ι = iota j
  hn : p.d.s.n = 25001
  ha : q.Alarms φ W u p.B s m
  hr : ∀ᶠ R in atTop, ∀ᶠ K in atTop, Vary.AtWave W φ m p.B K R
  close : ∀ z, q.RecordedClose φ W u j (Shape.laws φ W u z)
  inside : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        Nonempty (q.Interior φ W p.d s m p.B J A k (q.Mark (i n) (a n) k))

theorem wave_rows [StandardBorelSpace Ω] [Nonempty Ω]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ j in atTop, ∀ u : ℝ, Nonempty (WaveRow φ W j u) := by
  filter_upwards [limiting_records φ W] with j hj u
  obtain ⟨q,p,hb,hβ,hi,hn,⟨s,m,t,_,⟨g⟩,hd,hδ,hH,hL,J,A,hs,h⟩,hc⟩ := hj u
  have hu : p.d.s.β ≤ 1/100000000 := by
    have hh : b j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    rw [hβ,Single.beta]
    linarith
  refine ⟨⟨q,p,s,m,g,J,A,hL,hs,hb,hβ,hi,hn,t,
    Vary.wave_family g hH p.ranges.positive hδ hu,hc,?_⟩⟩
  intro i a x hi' hx
  filter_upwards [q.interior_exists φ W u p.d s m p.comparison.single t
    (p.ranges.available s m t.basis) hd hu h i a x hi' hx,
    q.genuine φ W u p.continuation i a x hi' hx] with k hk hv
  filter_upwards [hk,hv] with n hh hv'
  exact hh hv'

end Trajectory.Chart
end Critical

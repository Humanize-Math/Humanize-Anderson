import PaperAlignment.WaveRowShift
import Critical.SeedNear

/-! The entry at which the two measurements are compared is within
O(1/N) of the identity. The constant precedes the dyadic index, the
terminal cutoff, the choice of a mesh and the interior face. -/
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

theorem matrix_uniform (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ b : ℝ, |b| ≤ R → Modes.matrixCube (a.q.Mark i b k).G (C / scale k) := by
  obtain ⟨C,δ,hC,_,h⟩ := a.p.comparison.single.propagate hR
  have ht := (a.q.model φ (Seed.copy W 0)).diverges (u := u)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with k hk
  filter_upwards [hk,ht.eventually (eventually_gt_atTop k)] with i hi hu
  intro b hb
  exact (hi b hb).matrix_bound hC le_rfl hu

theorem matrix_bound {i : ℕ → Cutoff} {b : ℕ → ℝ} {x : ℝ}
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto b atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      Modes.matrixCube (a.q.Mark (i n) (b n) k).G (C / scale k) := by
  obtain ⟨C,hC,hh⟩ := a.matrix_uniform (|x|+1) (by positivity)
  have hb : ∀ᶠ n in atTop, |b n| ≤ |x|+1 := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with k hk
  filter_upwards [hi.eventually hk,hb] with n hn hn'
  exact hn _ hn'

end WaveRow
end Trajectory.Chart
end Critical

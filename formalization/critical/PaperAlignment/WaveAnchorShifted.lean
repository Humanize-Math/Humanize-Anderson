import PaperAlignment.WaveAnchorRecord
import PaperAlignment.WaveAnchorMatrix
import PaperAlignment.WaveInteriorEntries
import PaperAlignment.WaveBareCombine

/-! Uniform power estimate on the actual wave row. All sample and
measurement parameters are supplied by the row. The same choice works
for every active section of the indicated mesh. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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



theorem kinetic_rate [StandardBorelSpace Ω] [Nonempty Ω]
    {i : ℕ → Cutoff} {b : ℕ → ℝ} {x : ℝ}
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto b atTop (𝓝 x)) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ w : a.Point k (a.q.Mark (i n) (b n) k), a.Active w →
      ∀ l r, |w.v.fixedTensor (Shield.law P) l r - a.nativeTensor w l r| ≤
        1*scale k^(-(1/20:ℝ))/scale k := by
  obtain ⟨H,_,hH⟩ := a.matrix_bound hi hx
  obtain ⟨J,_,hJ⟩ := a.interior_entries
  filter_upwards [hH,hJ,scale_tendsto.eventually
    (recorded_kinetic W φ a.m a.q.L a.p.B H J)] with k hm he hk
  filter_upwards [hm] with n hn
  intro w hw l r
  let p := a.q.Mark (i n) (b n) k
  let y := recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w
  have hf : y.field = a.nativeField w := a.interior_field w
  have he' := he w hw 2 (by decide)
  rw [←hf] at he'
  have hg : diagonalMean P y =
      (fun z => ∫ ω, TwoLoop.Physical.obs z (a.nativeField w ω) ∂supply P) := by
    unfold diagonalMean
    rw [hf]
  have h := hk p w.r w.h w.ht w.hp w.hd w.w w.hw hn he' w.v w.hv l r
  change |w.v.fixedTensor (Shield.law P) l r -
    (p.G + TwoLoop.Physical.matrix (diagonalMean P y)) l r| ≤ _ at h
  rw [hg] at h
  exact h

theorem kinetic_shift [StandardBorelSpace Ω] [Nonempty Ω] : a.KineticShift := by
  intro i b x hi hx
  exact ⟨1,1/20,by norm_num,a.kinetic_rate hi hx⟩

end WaveRow
end Trajectory.Chart
end Critical

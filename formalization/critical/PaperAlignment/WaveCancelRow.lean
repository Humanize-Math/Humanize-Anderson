import PaperAlignment.WaveCancelRecord
import PaperAlignment.WaveAnchorMatrix
import PaperAlignment.WaveInteriorEntries
import PaperAlignment.WaveBareCombine
import PaperAlignment.WaveMixedFalls

/-! Synchronization with the actual interior section. The exponent is
fixed and the constant is uniform over the chosen rows and mesh ties. -/
noncomputable section
namespace Critical.Trajectory.Chart.WaveRow
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open FirstContact Single Shield Waves
open Reset Reset.Comparison
variable {u : ℝ} {j : ℕ} (a : WaveRow φ W j u)

theorem variance_quarter [StandardBorelSpace Ω] [Nonempty Ω]
    (hf : CancelRecordFall W φ a.m a.q.L a.p.B)
    {i : ℕ → Cutoff} {b : ℕ → ℝ} {x : ℝ}
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto b atTop (𝓝 x)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ w : a.Point k (a.q.Mark (i n) (b n) k), a.Active w →
      a.nativeVariance w ≤ (4*Real.pi^2/Single.beta j)/scale k →
      |w.v.fixedVariance (Shield.law P) - a.nativeVariance w| ≤
        D*scale k^(-(1/4:ℝ))/(scale k)^2 := by
  obtain ⟨K,hK,hm⟩ := a.matrix_bound hi hx
  obtain ⟨C,_,he⟩ := a.interior_entries
  have hb : 0 < Single.beta j := by rw [←a.hβ]; exact a.s.beta
  obtain ⟨D,hD,hr⟩ := cancel_record W φ a.m a.q.L a.p.B hf hK
    (by positivity : 0 < 4*Real.pi^2/Single.beta j) C
  refine ⟨D,hD,?_⟩
  filter_upwards [hm,he,scale_tendsto.eventually hr] with k hk he' hr'
  filter_upwards [hk] with n hn
  intro w ha hv
  have hentry := he' w ha
  have hf' := a.interior_field w
  rw [←hf'] at hentry
  have hh := hr' _ w.r w.h w.ht w.hp w.hd w.w w.v w.hv hn hentry
  rw [hf'] at hh
  exact hh hv

theorem variance_shift_of_fall [StandardBorelSpace Ω] [Nonempty Ω]
    (hf : CancelRecordFall W φ a.m a.q.L a.p.B) : a.VarianceShift := by
  intro i b x hi hx
  obtain ⟨D,_,h⟩ := a.variance_quarter hf hi hx
  exact ⟨D,1/4,by norm_num,h⟩

theorem variance_shift [StandardBorelSpace Ω] [Nonempty Ω] :
    a.VarianceShift :=
  a.variance_shift_of_fall (cancel_record_fall W φ a.m a.q.L a.p.B a.g.profiles)

end Critical.Trajectory.Chart.WaveRow
end

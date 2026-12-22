import PaperAlignment.Unconditional
import PaperAlignment.ReadoutRecovery
import Critical.PaperTheorem
import FixedMass.Talenti

/-! Section 14 with the prescribed observable and the proved Sobolev input.
The kernel family is constructed on every realization of the stated noise. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable (φ : UnitTorusMollifier)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- Theorem 1.1 together with the recovery formula for the unique family. -/
theorem critical_window_paper_readout (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧ PaperMassRecovery ν := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨ν,hν,hu⟩ := Paper.critical_window φ W u
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  have hm := Trajectory.Chart.motion_complete φ V hT
  obtain ⟨ρ,_,hf⟩ := (hm.selected (u:=u) hT).observations hT
  obtain ⟨β,q,hq,_⟩ := hf.exists
  exact ⟨ν,⟨hν,hq.paper_recovery (hν.windowLimit.change_noise V)⟩,fun η hη => hu η hη.1⟩

/-- One explicit dyadic sequence works for every pair of masses.
The conditions on the constants precede the quantifiers over the two masses. -/
theorem mass_difference_paper_readout (u : ℝ) :
    ∃ (c b β ι : ℝ) (n : ℕ), 0 < c ∧ 0 < ι ∧ ι < β ∧ β < b ∧
      40*ι < (β/10)/4 ∧ 8*β < ((n:ℝ)-1)*ι ∧
      16*b + 4*β + 4*ι < c/2 ∧
      (∀ᶠ i in atTop, let N := scale i
        2*Real.exp (-b*N)^2 ≤ Real.exp (-β*N)^2 ∧
        Continuous (paperJ n b β ι N) ∧
        (∀ x, |paperJ n b β ι N x| ≤ Real.exp (c*N/2)) ∧
        (∀ x y, |paperJ n b β ι N x - paperJ n b β ι N y| ≤
          Real.exp (c*N/2)*dist x y)) ∧
      ∀ {ν : ℝ → Law}, KernelFamily φ W u ν →
      ∀ m₁ m₂, Tendsto (fun i =>
        (∫ x, paperJ n b β ι (scale i) x ∂(ν m₂ : Measure Fourier)) -
        (∫ x, paperJ n b β ι (scale i) x ∂(ν m₁ : Measure Fourier)))
        atTop (𝓝 (m₂-m₁)) := by
  obtain ⟨ν,⟨hν,c,b,β,ι,n,hc,hi,hβ,hb,hd,hn,hgap,hsize,hlim⟩,_⟩ :=
    critical_window_paper_readout φ W u
  refine ⟨c,b,β,ι,n,hc,hi,hβ,hb,hd,hn,hgap,hsize,?_⟩
  intro η hη
  rw [hη.independent hν]
  exact hlim

#print axioms Critical.critical_window_paper_readout
#print axioms Critical.mass_difference_paper_readout

end Critical

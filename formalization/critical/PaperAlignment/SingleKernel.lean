import PaperAlignment.SingleObservations
import PaperAlignment.SingleParameters
import PaperAlignment.SingleUpgrade
import PaperAlignment.SingleDifference
import PaperAlignment.SingleRates
import Critical.CountableNoise

/-! Part II, §19. The deterministic calibration difference for the *whole*
prescribed countable list is a consequence of the physical estimates. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Trajectory
open Trajectory.Chart Trajectory.FirstContact Shield Shield.Alarm.Selection
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1650000

theorem prescribed {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ j in atTop, ∀ u : ℝ, ∃ (q : Chart) (p : q.FixedObservations φ W u alpha),
      p.d.s.b = b j ∧ p.d.s.β = beta j ∧ p.d.s.ι = iota j ∧ p.d.s.n = 25001 := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [tested φ W] with j hj u
  obtain ⟨p,hp⟩ := hj
  obtain ⟨q,w,hw,hb,hi,hn⟩ := (hp.inputs (u := u) hT).single_observations
    hT le_rfl le_rfl p.rate p.upper p.tiny
  have hle : w.d.s.n ≤ 25001 := by
    rw [hn]
    exact (by decide : (16002:ℕ) ≤ 25001)
  obtain ⟨v,hv⟩ := increase_fixed w 25001 hle
  refine ⟨q,v,?_⟩
  rw [hv]
  exact ⟨hb,hw,hi,rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {shift : ℝ → ℝ} {ν : ℝ → ℝ → Law} {T : ℕ → ℕ → Fourier → ℝ}

theorem differences (hf : ∀ θ, KernelFamily φ W (shift θ) (ν θ)) :
    ∀ᶠ j in atTop, ∀ θ m₁ m₂, Tendsto (fun k =>
      (∫ x, massReadout j k x ∂(ν θ m₂ : Measure Fourier)) -
      (∫ x, massReadout j k x ∂(ν θ m₁ : Measure Fourier))) atTop (𝓝 (m₂-m₁)) := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  filter_upwards [prescribed φ V] with j hj θ m₁ m₂
  obtain ⟨q,p,hb,hβ,hi,hn⟩ := hj (shift θ)
  have he := p.single_difference ((hf θ).windowLimit.change_noise V) m₁ m₂
  rw [hb,hβ,hi,hn] at he
  exact he

theorem kernel_of_concentration (hf : ∀ θ, KernelFamily φ W (shift θ) (ν θ))
    (ht : ∀ j k, Measurable (T j k))
    (hb : ∀ j k, Measurable (calibration ν massReadout j k))
    (hc : ∀ θ m, ∀ᶠ j in atTop, ThetaRate (ν θ m) (T j) θ)
    (hm : ∀ θ m, ∀ᶠ j in atTop, MassRate (ν θ m) j) :
    KernelRecovers ν (decode ν T massReadout) := by
  refine kernel_recovery_of_rates hf ht hb hc hm ?_
  intro θ m
  filter_upwards [differences hf] with j hj
  have h := hj θ 0 m
  rw [sub_zero] at h
  exact h

end Critical.Single

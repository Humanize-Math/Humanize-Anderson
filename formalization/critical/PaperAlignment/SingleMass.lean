import PaperAlignment.SingleControlObservations
import PaperAlignment.SingleControlUpgrade

/-! Part II, §19. The mass fluctuation and the almost sure calibrated
mass recovery are proved for the prescribed physical observables. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Trajectory
open Trajectory.Chart Trajectory.FirstContact Shield Shield.Alarm.Selection
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1650000

theorem prescribed_controlled {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ j in atTop, ∀ u : ℝ, ∃ (q : Chart) (p : q.FixedObservations φ W u alpha),
      p.d.s.b = b j ∧ p.d.s.β = beta j ∧ p.d.s.ι = iota j ∧ p.d.s.n = 25001 ∧ p.Controlled := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [tested φ W] with j hj u
  obtain ⟨p,hp⟩ := hj
  obtain ⟨q,w,hw,hb,hi,hn,hv⟩ := (hp.inputs (u := u) hT).controlled_observations
    hT le_rfl le_rfl p.rate p.upper p.tiny
  have hle : w.d.s.n ≤ 25001 := by
    rw [hn]
    exact (by decide : (16002:ℕ) ≤ 25001)
  obtain ⟨v,he,hc⟩ := increase_controlled w 25001 hle hv
  refine ⟨q,v,?_,?_,?_,?_,hc⟩ <;> rw [he]
  · exact hb
  · exact hw
  · exact hi
  · rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {shift : ℝ → ℝ} {ν : ℝ → ℝ → Law} {T : ℕ → ℕ → Fourier → ℝ}


theorem mass_rates (hf : ∀ θ, KernelFamily φ W (shift θ) (ν θ)) :
    ∀ᶠ j in atTop, ∀ θ m, MassRate (ν θ m) j := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  filter_upwards [prescribed_controlled φ V] with j hj θ m
  obtain ⟨q,p,hb,hβ,hi,hn,hv⟩ := hj (shift θ)
  exact p.mass_rate hv ((hf θ).windowLimit.change_noise V) hb hβ hi hn m

theorem massone (hf : ∀ θ, KernelFamily φ W (shift θ) (ν θ)) :
    ∀ᶠ j in atTop, ∀ θ m, MassRate (ν θ m) j ∧
      ∀ᵐ x ∂(ν θ m : Measure Fourier), Tendsto (fun k =>
        massReadout j k x - calibration ν massReadout j k θ) atTop (𝓝 m) := by
  filter_upwards [mass_rates hf,differences hf] with j hj hd θ m
  have he := hd θ 0 m
  rw [sub_zero] at he
  exact ⟨hj θ m,ae_mass (fun k => (massReadout_continuous j k).measurable)
    (massReadout_integrable _ j) (hj θ m).summable he⟩

theorem kernel_of_theta (hf : ∀ θ, KernelFamily φ W (shift θ) (ν θ))
    (ht : ∀ j k, Measurable (T j k))
    (hb : ∀ j k, Measurable (calibration ν massReadout j k))
    (hc : ∀ θ m, ∀ᶠ j in atTop, ThetaRate (ν θ m) (T j) θ) :
    KernelRecovers ν (decode ν T massReadout) :=
  kernel_of_concentration hf ht hb hc (fun θ m => (mass_rates hf).mono fun _ hj => hj θ m)

end Critical.Single

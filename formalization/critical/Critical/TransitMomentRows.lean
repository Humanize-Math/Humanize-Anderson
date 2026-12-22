import Critical.JointOffGrid
import Critical.ContactNoise

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}



namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

variable {Z Y T I : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace T] {μ : Measure Z} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Passing from the independent presentation of the tape to its
restored presentation does not change the joint law of the cells. -/
theorem restored [Fintype I] {G : Z → T} {F : Y → T} (hg : Measurable G)
    (hf : Measurable F) (he : μ.map G = ν.map F)
    {X : I → T → ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun (fun i => X i ∘ F) ν) :
    iIndepFun (fun i => X i ∘ G) μ := by
  have ht {H : Type} [MeasurableSpace H] (v : T → H) (hv : Measurable v) :
      μ.map (v ∘ G) = ν.map (v ∘ F) := by
    rw [← Measure.map_map hv hg,← Measure.map_map hv hf,he]
  have h₀ := ht (fun x i => X i x) (measurable_pi_lambda _ hm)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hg).aemeasurable)]
  refine h₀.trans (((iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hf).aemeasurable)).mp
    hi).trans ?_)
  exact congrArg Measure.pi (funext fun i => (ht _ (hm i)).symm)

/-- Average a localized measurement over a fibre of the visible tape.
Local stability is only required between genuine input samples. -/
theorem localize [StandardBorelSpace Z] [Nonempty Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (G : Z → T) (F : Z → ℝ) (hg : Measurable G) (hf : Measurable F)
    (hs : MeasurableSet {x : T × Z | G x.2 = x.1}) {B e : ℝ}
    (hb : ∀ z, |F z| ≤ B)
    (he : ∀ z u, G z = G u → |F z - F u| ≤ e) :
    ∃ V : T → ℝ, Measurable V ∧ (∀ t, |V t| ≤ B) ∧
      (∀ᵐ z ∂μ, |F z - V (G z)| ≤ e) ∧ (∫ z, V (G z) ∂μ) = ∫ z, F z ∂μ := by
  let κ := condDistrib (id : Z → Z) G μ
  have hm : ∀ᵐ x ∂((μ.map G) ⊗ₘ κ), G x.2 = x.1 := by
    unfold κ
    rw [compProd_map_condDistrib measurable_id.aemeasurable]
    rw [ae_map_iff (hg.prodMk measurable_id).aemeasurable hs]
    exact .of_forall fun _ => rfl
  have hκ : ∀ᵐ z ∂μ, ∀ᵐ u ∂κ (G z), G u = G z :=
    ae_of_ae_map hg.aemeasurable (Measure.ae_ae_of_ae_compProd hm)
  have hi {α : Measure Z} [IsProbabilityMeasure α] : Integrable F α :=
    (integrable_const B).mono' hf.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  refine ⟨fun t => ∫ z, F z ∂κ t, (hf.stronglyMeasurable.integral_kernel).measurable,?_,?_,?_⟩
  · intro t
    rw [← Real.norm_eq_abs]
    simpa using
      (norm_integral_le_of_norm_le (integrable_const B)
        (.of_forall fun z => show ‖F z‖ ≤ B by rw [Real.norm_eq_abs]; exact hb z) (μ:=κ t))
  · filter_upwards [hκ] with z hz
    have hu := norm_integral_le_of_norm_le (integrable_const e) (f := fun u => F z-F u)
      (hz.mono fun u h => by rw [Real.norm_eq_abs]; exact he z u h.symm)
    rw [integral_sub (integrable_const _) hi,integral_const,integral_const] at hu
    simpa [Real.norm_eq_abs] using hu
  · have hc := condExp_ae_eq_integral_condDistrib hg measurable_id.aemeasurable
      hf.stronglyMeasurable (show Integrable (F ∘ id) μ from hi)
    exact (integral_congr_ae hc.symm).trans (integral_condExp hg.comap_le)

end Gauge.Strip
end Critical.Shield.Method.Vary

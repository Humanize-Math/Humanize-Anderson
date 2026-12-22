import Critical.JointOffCells
import FixedMass.RegionalProductAverageMoments
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Conditional averaging of a real cell given a local snapshot.
This works for the original sample space, without a standard Borel
assumption on it. Only the conditional distribution of a real scalar
is used. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Filter ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 600000

variable {Z T : Type*} [mZ : MeasurableSpace Z] [mT : MeasurableSpace T]
  {μ : Measure Z} [IsProbabilityMeasure μ] {G : Z → T} {F : Z → ℝ}

theorem cell_jensen (hg : Measurable G) (hf : Measurable F) (hi : Integrable F μ) (p : ℕ)
    (hp : Integrable (fun z => |F z|^p) μ) :
    let Y := μ[F|mT.comap G]
    Integrable (fun z => |Y z|^p) μ ∧ (∫ z, |Y z|^p ∂μ) ≤ ∫ z, |F z|^p ∂μ := by
  intro Y
  let V := fun z => |F z|^p
  let A := μ[V|mT.comap G]
  have hga := hg.aemeasurable (μ := μ)
  have hfa := hf.aemeasurable (μ := μ)
  have hd : Integrable (fun x : T × ℝ => x.2) (μ.map fun z => (G z,F z)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable (hga.prodMk hfa)).mpr hi
  have he : Integrable (fun x : T × ℝ => |x.2|^p) (μ.map fun z => (G z,F z)) :=
    (integrable_map_measure (measurable_snd.abs.pow_const p).aestronglyMeasurable
      (hga.prodMk hfa)).mpr hp
  have ht : ∀ᵐ z ∂μ, |Y z|^p ≤ A z := by
    filter_upwards [hd.condDistrib_ae hga hfa,he.condDistrib_ae hga hfa,
      condExp_ae_eq_integral_condDistrib' hg hi,
      condExp_ae_eq_integral_condDistrib hg hfa
        (measurable_id.abs.pow_const p).stronglyMeasurable hp] with z h1 h2 h3 h4
    unfold Y A V
    dsimp only [id] at h4
    rw [h3,h4]
    exact abs_integral_pow_le_integral_abs_pow (X := fun x : ℝ => x) (n := p) h1 h2
  have ha : Integrable A μ := integrable_condExp
  have hy : Measurable Y := (stronglyMeasurable_condExp.mono hg.comap_le).measurable
  have hi' : Integrable (fun z => |Y z|^p) μ := by
    refine ha.mono' (hy.abs.pow_const p).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs,abs_pow,abs_abs] using ht
  exact ⟨hi',(integral_mono_ae hi' ha ht).trans_eq (integral_condExp hg.comap_le)⟩

theorem cell_local {e : ℝ} (hg : Measurable G) (hf : Measurable F) (hi : Integrable F μ)
    (U : T → ℝ) (hu : Measurable U) (hd : ∀ z, |F z - U (G z)| ≤ e) :
    ∀ᵐ z ∂μ, |F z - (μ[F|mT.comap G]) z| ≤ 2*e := by
  let Y := U ∘ G
  let D := mT.comap G
  have hy : Measurable[D] Y := hu.comp (Measurable.of_comap_le le_rfl)
  have hd' : Integrable (F-Y) μ := by
    refine (integrable_const e).mono' (hf.sub (hu.comp hg)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hd z
  have hi' : Integrable Y μ := by simpa only [sub_sub_cancel] using hi.sub hd'
  have he₁ := condExp_mono (m := D) hd' (integrable_const e)
    (Eventually.of_forall fun z => (abs_le.mp (hd z)).2)
  have he₂ := condExp_mono (m := D) (integrable_const (-e)) hd'
    (Eventually.of_forall fun z => (abs_le.mp (hd z)).1)
  have hm : D ≤ mZ := hg.comap_le
  rw [condExp_const hm] at he₁ he₂
  have he₃ := condExp_sub hi hi' D
  rw [condExp_of_stronglyMeasurable hm hy.stronglyMeasurable hi'] at he₃
  filter_upwards [he₁,he₂,he₃] with z h1 h2 h3
  have h4 : |F z-Y z| ≤ e := hd z
  change |F z-(μ[F|D]) z| ≤ 2*e
  change (μ[F-Y|D]) z = (μ[F|D]) z - Y z at h3
  rw [abs_le] at h4 ⊢
  constructor <;> linarith

theorem average {e : ℝ} (hg : Measurable G) (hf : Measurable F)
    (hp : ∀ p : ℕ, Integrable (fun z => |F z|^p) μ)
    (U : T → ℝ) (hu : Measurable U) (hd : ∀ z, |F z - U (G z)| ≤ e) :
    ∃ V : T → ℝ, Measurable V ∧ (∫ z, V (G z) ∂μ) = (∫ z, F z ∂μ) ∧
      (∀ᵐ z ∂μ, |F z - V (G z)| ≤ 2*e) ∧
      ∀ p : ℕ, Integrable (fun z => |V (G z)|^p) μ ∧
        (∫ z, |V (G z)|^p ∂μ) ≤ (∫ z, |F z|^p ∂μ) := by
  have hi : Integrable F μ := by
    apply (integrable_norm_iff hf.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs,pow_one] using hp 1
  obtain ⟨V,hV,he⟩ := (stronglyMeasurable_condExp (μ := μ) (m := mT.comap G)
    (f := F)).exists_eq_measurable_comp
  refine ⟨V,hV.measurable,?_,?_,?_⟩
  · have h := integral_condExp (μ := μ) (f := F) hg.comap_le
    rw [he] at h
    exact h
  · have h := cell_local hg hf hi U hu hd
    rw [he] at h
    exact h
  · intro p
    have h := cell_jensen hg hf hi p (hp p)
    dsimp only at h
    rw [he] at h
    exact h

end Critical.Shield.Alarm.OffBall


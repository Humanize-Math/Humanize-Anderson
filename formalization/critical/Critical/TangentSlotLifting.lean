import Critical.TangentSlotTwin
import Critical.AnnulusSequence

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotCommonFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

open Tangent.Cylindrical
open scoped ProbabilityTheory

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → E}

omit [NormedSpace ℝ E] in
/-- A translated tape can be lifted to a genuine sample in any given almost sure set. -/
theorem lift_visible (hf : Measurable F) {p : Y → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ x ∂ν.map F, ∃ y : Y, F y = x ∧ p y := by
  obtain ⟨s,hs,hsm,hs0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let κ := condDistrib (id : Y → Y) F ν
  have hm : ∀ᵐ z ∂((ν.map F) ⊗ₘ κ), F z.2 = z.1 ∧ z.2 ∉ s := by
    unfold κ
    rw [compProd_map_condDistrib measurable_id.aemeasurable]
    apply (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      ((measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).inter
        (measurable_snd hsm.compl))).mpr
    exact (show ∀ᵐ y ∂ν, y ∉ s from ae_iff.mpr (by simpa using hs0)).mono
      (fun _ hy => ⟨rfl,hy⟩)
  filter_upwards [Measure.ae_ae_of_ae_compProd hm] with x hx
  obtain ⟨y,hxy,hy⟩ := hx.exists
  exact ⟨y,hxy,Classical.byContradiction fun hn => hy (hs hn)⟩

/-- Two lifts with exactly the same tape increment at every positive step.
First take a countable dense set of admissible translations, then use
one approximating sequence for each tangent direction. -/
theorem paired_chords (hf : Measurable F) (hr : Rich (ν.map F))
    {μ : Measure (Y × Y)} (h₁ : MeasurePreserving Prod.fst μ ν)
    (h₂ : MeasurePreserving Prod.snd μ ν)
    {p : Y → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ z ∂μ, ∀ e : E, ∃ (θ : ℕ → ℝ) (u v : ℕ → Y), Tendsto θ atTop (𝓝 0) ∧
      (∀ n, p (u n) ∧ p (v n)) ∧ Chord θ (F ∘ u) (fun _ => F z.1) (F z.1) e ∧
      Chord θ (F ∘ v) (fun _ => F z.2) (F z.2) e ∧
      ∀ n, F (u n) - F z.1 = F (v n) - F z.2 := by
  obtain ⟨b,hb,ha⟩ := hr
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto θ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (n) : θ n ≠ 0 := by unfold θ; positivity
  have he : ∀ᵐ y ∂ν, ∀ i n, ∃ y', F y' = F y + θ n • b i ∧ p y' := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ?_
    exact ae_of_ae_map hf.aemeasurable ((ha i (θ n)).ae (lift_visible hf hp))
  filter_upwards [h₁.quasiMeasurePreserving.ae he,h₂.quasiMeasurePreserving.ae he] with z hq hs
  intro e
  obtain ⟨c,hc,htc⟩ := mem_closure_iff_seq_limit.mp (hb e)
  choose a he' using hc
  have hh : Tendsto (fun n => b (a n)) atTop (𝓝 e) := htc.congr fun n => (he' n).symm
  choose u hu hp₁ using fun n => hq (a n) n
  choose v hv hp₂ using fun n => hs (a n) n
  have aux {w : Y} {g : ℕ → Y} (hg : ∀ n, F (g n) = F w + θ n • b (a n)) :
      Chord θ (F ∘ g) (fun _ => F w) (F w) e := by
    refine ⟨.of_forall hn,?_,tendsto_const_nhds,?_⟩
    · have h := (tendsto_const_nhds (x:=F w)).add (ht.smul hh)
      rw [zero_smul,add_zero] at h
      exact h.congr fun n => (hg n).symm
    · exact hh.congr fun n => by
        rw [Function.comp_apply,hg,add_sub_cancel_left,inv_smul_smul₀ (hn n)]
  refine ⟨θ,u,v,ht,fun n => ⟨hp₁ n,hp₂ n⟩,aux hu,aux hv,fun n => ?_⟩
  rw [hu,hv,add_sub_cancel_left,add_sub_cancel_left]

end Critical.Shield.Method.Vary


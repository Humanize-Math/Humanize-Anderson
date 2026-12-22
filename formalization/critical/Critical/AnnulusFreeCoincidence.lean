import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {α D : Type} [MeasurableSpace α] [MeasurableSpace D] {μ : Measure α}
  [IsProbabilityMeasure μ]

/-- Joint realization of two records with identical laws, preserving the original
distribution on each copy of the experiment. -/
theorem couple [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace D] [AddGroup D] [MeasurableSub₂ D]
    {X Y : α → D} (hx : Measurable X) (hy : Measurable Y) (he : μ.map X = μ.map Y) :
    ∃ ν : Measure (α × α), MeasurePreserving Prod.fst ν μ ∧ MeasurePreserving Prod.snd ν μ ∧
      ∀ᵐ p ∂ν, X p.2 = Y p.1 := by
  let κ := condDistrib (id : α → α) X μ
  let ν := μ ⊗ₘ κ.comap Y hy
  have hm : Measurable (fun p : α × α => (Y p.1,p.2)) := (hy.comp measurable_fst).prodMk measurable_snd
  have hn : Measurable (fun x : α => (X x,x)) := hx.prodMk measurable_id
  have law : ν.map (fun p => (Y p.1,p.2)) = μ.map (fun x => (X x,x)) := by
    change ν.map _ = μ.map (fun x => (X x,id x))
    rw [← compProd_map_condDistrib measurable_id.aemeasurable, he]
    ext s hs
    rw [Measure.map_apply hm hs,
      show ν = μ ⊗ₘ κ.comap Y hy from rfl,
      Measure.compProd_apply (hm hs),
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hy]
    rfl
  refine ⟨ν,⟨measurable_fst, Measure.fst_compProd _ _⟩,⟨measurable_snd,?_⟩,?_⟩
  · have hh := congrArg (Measure.map Prod.snd) law
    rw [Measure.map_map measurable_snd hm,
      Measure.map_map measurable_snd hn] at hh
    exact hh.trans Measure.map_id
  · have ha : ∀ᵐ p ∂ν.map (fun p => (Y p.1,p.2)), X p.2 = p.1 := by
      rw [law]
      apply (ae_map_iff hn.aemeasurable
        (measurableSet_eq_fun (hx.comp measurable_snd) measurable_fst)).mpr
      exact .of_forall fun _ => rfl
    exact ae_of_ae_map hm.aemeasurable ha

theorem coordinates {I : Type} {X Y : α → I → D} (hx : Measurable X) (hy : Measurable Y)
    (h : ∀ s : Finset I, μ.map (fun ω (i : s) => X ω i) = μ.map (fun ω (i : s) => Y ω i)) :
    μ.map X = μ.map Y := by
  apply ext_of_generate_finite (measurableCylinders (fun _ : I => D))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro S hS
    obtain ⟨j,T,hT,rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (I → D) → (j → D)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : I)
    rw [cylinder, ← Measure.map_apply hr hT, ← Measure.map_apply hr hT,
      Measure.map_map hr hx, Measure.map_map hr hy]
    exact congrArg (fun m : Measure (j → D) => m T) (h j)
  · rw [Measure.map_apply hx MeasurableSet.univ, Measure.map_apply hy MeasurableSet.univ]
    simp

end Critical.Tangent.FreeSum

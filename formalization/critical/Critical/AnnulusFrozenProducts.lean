import Critical.AnnulusFrozenRaw

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenProductsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open MeasureTheory.Measure

/-- Pair the two independent white-noise samples at every scale. The
maps at the different scales may use unrelated spatial cutoffs. -/
theorem levelwise {D : Type} [MeasurableSpace D] (g : Ω → D) (hm : Measurable g)
    (Q : ℕ → Ω × Ω → D)
    (hh : ∀ i, MeasurePreserving (Q i) ((P : Measure Ω).prod P) ((P : Measure Ω).map g)) :
    ((ν₀).prod (ν₀)).map (fun z i => Q i (z.1 i,z.2 i)) =
    (ν₀).map (fun z i => g (z i)) := by
  letI : IsProbabilityMeasure ((P : Measure Ω).map g) := isProbabilityMeasure_map hm.aemeasurable
  have hQ : Measurable (fun z : (ℕ → Ω) × (ℕ → Ω) => fun i => Q i (z.1 i,z.2 i)) :=
    measurable_pi_lambda _ fun i => (hh i).measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hg : Measurable (fun z : ℕ → Ω => fun i => g (z i)) :=
    measurable_pi_lambda _ fun i => hm.comp (measurable_pi_apply i)
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ => D))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro S hS
    obtain ⟨j,A,hA,rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (ℕ → D) → (j → D)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
    rw [cylinder,← Measure.map_apply hr hA,← Measure.map_apply hr hA,
      Measure.map_map hr hQ,Measure.map_map hr hg]
    have hu : MeasurePreserving (j.restrict : (ℕ → Ω) → (j → Ω)) ν₀
        (Measure.pi fun _ : j => (P : Measure Ω)) :=
      ⟨measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ),
       Measure.infinitePi_map_restrict (fun _ : ℕ => (P : Measure Ω))⟩
    have hp := (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow Ω Ω j)
      (measurePreserving_arrowProdEquivProdArrow Ω Ω j
        (fun _ => (P : Measure Ω)) (fun _ => (P : Measure Ω)))).comp (hu.prod hu)
    have hl := (measurePreserving_pi (fun _ : j => (P : Measure Ω).prod P)
      (fun _ => (P : Measure Ω).map g) (f := fun i => Q i.val) (fun i => hh i.val)).comp hp
    have hk := (measurePreserving_pi (fun _ : j => (P : Measure Ω))
      (fun _ => (P : Measure Ω).map g) (f := fun _ => g) (fun _ => ⟨hm,rfl⟩)).comp hu
    exact congrArg (fun M : Measure (j → D) => M A) (hl.map_eq.trans hk.map_eq.symm)
  · rw [Measure.map_apply hQ MeasurableSet.univ,Measure.map_apply hg MeasurableSet.univ,
      preimage_univ,preimage_univ,measure_univ,measure_univ]

/-- Lift one-noise couplings to the raw tapes without choosing pointwise
representatives common to an uncountable set of test functions. -/
theorem tape_product (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (Q : ℕ → ((RealTorusL2 → ℝ) × (RealTorusL2 → ℝ)) → (RealTorusL2 → ℝ))
    (hq : ∀ i, Measurable (Q i))
    (hl : ∀ i, ((P : Measure Ω).prod P).map
      (fun z => Q i ((fun f => W.evaluate f z.1),(fun f => W.evaluate f z.2))) =
      (P : Measure Ω).map (fun z f => W.evaluate f z)) :
    MeasurePreserving (fun z : Tape × Tape => fun i => Q i (z.1 i,z.2 i))
      ((tapeLaw W).prod (tapeLaw W)) (tapeLaw W) := by
  let g (z : Ω) (f : RealTorusL2) := W.evaluate f z
  have hg : Measurable g := measurable_pi_lambda _ fun f => W.measurable_evaluate _
  have hm : Measurable (fun z : Tape × Tape => fun i => Q i (z.1 i,z.2 i)) :=
    measurable_pi_lambda _ fun i => (hq i).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨hm,?_⟩
  have hu := (project_law W).prod (project_law W)
  rw [← hu.map_eq,Measure.map_map hm hu.measurable]
  exact levelwise (P := P) g hg (fun i z => Q i (g z.1,g z.2))
    (fun i => ⟨(hq i).comp ((hg.comp measurable_fst).prodMk (hg.comp measurable_snd)),hl i⟩)

end Pieces
end Critical.Tangent.Even

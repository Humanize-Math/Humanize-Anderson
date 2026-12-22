import Critical.AnnulusDirections
import Critical.SeedNoise

noncomputable section
namespace Critical.Tangent.Cylindrical
open TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
set_option maxHeartbeats 260000

variable {n : ℕ} {E : Fin n → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    {ν : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (ν i)]


theorem allowed_pi {u : ∀ i, E i} (h : ∀ i, Allowed (ν i) (u i)) :
    Allowed (Measure.pi ν) u := by
  induction n with
  | zero =>
    intro r
    have he : (fun x => x + r • u) = id := funext fun _ => Subsingleton.elim _ _
    rw [he]
    exact ⟨measurable_id, by rw [Measure.map_id]⟩
  | succ n ih =>
    let i : Fin (n+1) := 0
    let d (j : Fin n) := i.succAbove j
    let v (j : Fin n) := u (d j)
    have h₁ : Allowed (Measure.pi (fun j => ν (d j))) v :=
      ih (fun j => h (d j))
    let e := MeasurableEquiv.piFinSuccAbove E i
    have he := measurePreserving_piFinSuccAbove ν i
    have he' := he.symm e
    intro r
    have ha := h i r
    have hb := h₁ r
    have hc : Measure.QuasiMeasurePreserving
        (Prod.map (fun x => x + r • u i) (fun y => y + r • v))
        ((ν i).prod (Measure.pi (fun j => ν (d j))))
        ((ν i).prod (Measure.pi (fun j => ν (d j)))) := by
      refine ⟨ha.measurable.prodMap hb.measurable,?_⟩
      rw [← Measure.map_prod_map _ _ ha.measurable hb.measurable]
      exact ha.absolutelyContinuous.prod hb.absolutelyContinuous
    have hr := he'.quasiMeasurePreserving.comp (hc.comp he.quasiMeasurePreserving)
    have hh : (fun x => x + r • u) = e.symm ∘
        (Prod.map (fun x => x + r • u i) (fun y => y + r • v)) ∘ e := by
      funext x
      exact (e.symm_apply_apply (x+r • u)).symm
    rw [hh]
    exact hr

theorem rich_pi (h : ∀ i, Rich (ν i)) : Rich (Measure.pi ν) := by
  choose d hd ha using h
  obtain ⟨f,hf⟩ := exists_surjective_nat (Fin n → ℕ)
  refine ⟨Pi.map d ∘ f, ?_,fun k => allowed_pi fun i => ha i (f k i)⟩
  rw [DenseRange,Set.range_comp,hf.range_eq,Set.image_univ]
  exact DenseRange.piMap hd

variable {Ω : Type} [MeasurableSpace Ω]

theorem rich_tape (P : ProbabilityMeasure Ω) {X : ∀ i, Ω → E i}
    (hm : ∀ i, Measurable (X i)) (h : ∀ i, Rich ((P : Measure Ω).map (X i))) :
    Rich ((Seed.product P : Measure (ℕ → Ω)).map (fun z i => X i (z i))) := by
  have he := ((Seed.projections_independent P).precomp (Fin.val_injective (n:=n))).comp X hm
  have hh := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hm i).comp (measurable_pi_apply _)).aemeasurable)).mp he
  change (Seed.product P : Measure (ℕ → Ω)).map (fun z i => X i (z i)) =
    Measure.pi (fun i => (Seed.product P : Measure (ℕ → Ω)).map (X i ∘ (fun z => z i))) at hh
  have heq : ∀ i, (Seed.product P : Measure (ℕ → Ω)).map (X i ∘ (fun z => z i)) =
      (P : Measure Ω).map (X i) := by
    intro i
    rw [← Measure.map_map (hm i) (measurable_pi_apply _),Seed.projection_law]
  simp_rw [heq] at hh
  rw [hh]
  letI : ∀ i, IsProbabilityMeasure ((P : Measure Ω).map (X i)) :=
    fun i => isProbabilityMeasure_map (hm i).aemeasurable
  exact rich_pi h

end Critical.Tangent.Cylindrical

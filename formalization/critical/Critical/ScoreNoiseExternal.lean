import Critical.ScoreNoiseLine

/-!
# Fresh samples in the presence of external random data

Adjoin an arbitrary independent initial variable to the auxiliary tape.
The filtration includes that variable at time zero. Independence of a
fresh sample follows by integration over sections of a past event.
-/
noncomputable section
namespace Critical.ScoreNoise.External
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

abbrev Tape (Y T : Type) := Y × (ℕ → T)

variable {T Y X U : Type} [MeasurableSpace T] [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace U] (μ : Measure Y) [IsProbabilityMeasure μ]

def sectionAt (y : Y) (z : X × ℝ) : (Y × X) × ℝ := ((y,z.1),z.2)

theorem measurable_sectionAt (y : Y) : Measurable (sectionAt (X := X) y) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

omit [IsProbabilityMeasure μ] in
theorem split (ρ : Measure X) [SFinite ρ] (γ : Measure ℝ) [SFinite γ]
    {E : Set ((Y × X) × ℝ)} (he : MeasurableSet E) :
    ((μ.prod ρ).prod γ) E = ∫⁻ y, (ρ.prod γ) (sectionAt y ⁻¹' E) ∂μ := by
  have h := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ρ γ)
  rw [← h.map_eq,Measure.map_apply h.measurable he, Measure.prod_apply (he.preimage h.measurable)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem split_integral (ρ : Measure X) [SFinite ρ] (γ : Measure ℝ) [SFinite γ]
    {f : (Y × X) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(μ.prod ρ).prod γ) =
      ∫⁻ y, ∫⁻ z, f (sectionAt y z) ∂ρ.prod γ ∂μ := by
  have h := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ρ γ)
  rw [← h.map_eq,lintegral_map hf h.measurable]
  exact lintegral_prod _ (hf.comp h.measurable).aemeasurable

private def events (Y T : Type) [MeasurableSpace Y] [MeasurableSpace T] (n : ℕ) :
    MeasurableSpace (Tape Y T × ℝ) where
  MeasurableSet' E := MeasurableSet E ∧
    ∀ y, MeasurableSet[history T n] (sectionAt y ⁻¹' E)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ => @MeasurableSet.empty _ (history T n)⟩
  measurableSet_compl _ h := ⟨h.1.compl,fun y => (h.2 y).compl⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun i => (hf i).1,fun y => ?_⟩
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i => (hf i).2 y

def filtration (Y T : Type) [MeasurableSpace Y] [MeasurableSpace T] :
    Filtration ℕ (inferInstance : MeasurableSpace (Tape Y T × ℝ)) where
  seq := events Y T
  mono' _ _ h _ he := ⟨he.1,fun y => (history T).mono h _ (he.2 y)⟩
  le' _ _ he := he.1

theorem adapted {i : ℕ} {f : Tape Y T × ℝ → X} (hf : Measurable f)
    (hh : ∀ y, Measurable[history T i] (f ∘ sectionAt y)) :
    Measurable[filtration Y T i] f :=
  fun _ hs => ⟨hf hs,fun y => hh y hs⟩

theorem prior (j : ℕ) : Measurable[filtration Y T (j+1)]
    (fun z : Tape Y T × ℝ => ((z.1.1,past j z.1.2),z.2)) := by
  apply adapted
  · exact (measurable_fst.fst.prodMk ((measurable_past j).comp measurable_fst.snd)).prodMk
      measurable_snd
  intro y
  have hm := ScoreNoise.prior (T := T) j
  exact (measurable_const.prodMk hm.fst).prodMk hm.snd

theorem fresh (P : ProbabilityMeasure T) (v : ℝ≥0) {j : ℕ} {Z : Space T → U}
    {ν : Measure U} (h : Fresh ((Seed.product P : Measure (ℕ → T)).prod (gaussianReal 0 v))
      (history T) j Z ν) :
    Fresh ((μ.prod (Seed.product P : Measure (ℕ → T))).prod (gaussianReal 0 v))
      (filtration Y T) j (fun z => Z (z.1.2,z.2)) ν := by
  let ρ := (Seed.product P : Measure (ℕ → T))
  let γ := gaussianReal 0 v
  let F (z : Tape Y T × ℝ) := Z (z.1.2,z.2)
  have hm := h.adapted.mono ((history T).le _) le_rfl
  have hf : Measurable F := hm.comp (measurable_fst.snd.prodMk measurable_snd)
  have he {A : Set U} (ha : MeasurableSet A) :
      ((μ.prod ρ).prod γ) (F ⁻¹' A) = (ρ.prod γ) (Z ⁻¹' A) := by
    rw [split μ ρ γ (hf ha)]
    change (∫⁻ _ : Y, (ρ.prod γ) (Z ⁻¹' A) ∂μ) = _
    rw [lintegral_const,measure_univ,mul_one]
  refine ⟨adapted hf (fun _ => h.adapted),?_,?_⟩
  · ext A ha
    rw [Measure.map_apply hf ha,he ha,← Measure.map_apply hm ha]
    exact congrArg (fun m => m A) h.law
  apply (Indep_iff _ _ _).mpr
  rintro E _ hE ⟨A,hA,rfl⟩
  have h₁ : MeasurableSet E := hE.1
  have h₂ : ∀ y, MeasurableSet[history T j] (sectionAt y ⁻¹' E) := hE.2
  change ((μ.prod ρ).prod γ) (E ∩ F ⁻¹' A) =
    ((μ.prod ρ).prod γ) E * ((μ.prod ρ).prod γ) (F ⁻¹' A)
  rw [he hA,split μ ρ γ (h₁.inter (hf hA)),split μ ρ γ h₁,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  apply lintegral_congr
  intro y
  exact (Indep_iff _ _ _).mp h.independent _ _ (h₂ y) ⟨A,hA,rfl⟩

theorem past_independent (P : ProbabilityMeasure T) (j : ℕ) :
    IndepFun (fun w : Tape Y T => (w.1,past j w.2)) (fun w => w.2 j)
      (μ.prod (Seed.product P : Measure (ℕ → T))) := by
  let ρ := (Seed.product P : Measure (ℕ → T))
  have hf : Measurable (fun w : Tape Y T => (w.1,past j w.2)) :=
    measurable_fst.prodMk ((measurable_past j).comp measurable_snd)
  have hg : Measurable (fun w : Tape Y T => w.2 j) := (measurable_pi_apply j).comp measurable_snd
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have he : (μ.prod ρ) ((fun w : Tape Y T => w.2 j) ⁻¹' B) =
      ρ ((fun w : ℕ → T => w j) ⁻¹' B) := by
    rw [Measure.prod_apply (hg hB)]
    change (∫⁻ _ : Y, ρ ((fun w : ℕ → T => w j) ⁻¹' B) ∂μ) = _
    rw [lintegral_const,measure_univ,mul_one]
  rw [he,Measure.prod_apply ((hf hA).inter (hg hB)),Measure.prod_apply (hf hA),
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  apply lintegral_congr
  intro y
  exact (ScoreNoise.past_independent P j).measure_inter_preimage_eq_mul
    (Prod.mk y ⁻¹' A) B (measurable_prodMk_left hA) hB

end Critical.ScoreNoise.External

import Critical.JointWorld

/-!
# A conditional sampler with an exact source coordinate

For any chosen site, sampling the conditional law of the whole array
and replacing that site's coordinate by the conditioning argument leaves
the joint law unchanged. The projection formula then holds on every
point of a displaced line, including on null fibres of the sampler.
-/
noncomputable section
namespace Critical.Sampling
open MeasureTheory
set_option maxHeartbeats 150000

theorem conditional_section {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] [StandardBorelSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    {g : Y → X} {set : X × Y → Y} (hg : Measurable g) (hs : Measurable set)
    (h₁ : ∀ x y, g (set (x,y)) = x) (h₂ : ∀ y, set (g y,y) = y) :
    ∃ f : X × ℝ → Y, Measurable f ∧ (∀ x u, g (f (x,u)) = x) ∧
      (coin.prod (ρ.map g)).map (fun p => f (p.2,p.1)) = ρ := by
  let d (y : Y) := (g y,y)
  have hd : Measurable d := hg.prodMk measurable_id
  haveI : IsProbabilityMeasure (ρ.map d) := isProbabilityMeasure_map hd.aemeasurable
  obtain ⟨a,ha,hl⟩ := sample_pair (ρ.map d)
  let h (z : X × ℝ) := (z.1,a z)
  have hm : Measurable h := measurable_fst.prodMk ha
  let f := set ∘ h
  have hf : Measurable f := hs.comp hm
  refine ⟨f,hf,fun x u => h₁ _ _,?_⟩
  have hfst : (ρ.map d).fst = ρ.map g := by
    rw [Measure.fst,Measure.map_map measurable_fst hd]
    rfl
  rw [hfst] at hl
  change ((ρ.map g).prod coin).map h = ρ.map d at hl
  change (coin.prod (ρ.map g)).map (f ∘ Prod.swap) = _
  rw [← Measure.map_map hf measurable_swap,Measure.prod_swap]
  unfold f
  rw [← Measure.map_map hs hm,hl,Measure.map_map hs hd,
    show set ∘ d = id from funext h₂,Measure.map_id]

theorem full {A X Y V D Z : Type}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] [MeasurableSpace D] [MeasurableSpace Z]
    (μ : Measure A) (θ : Measure Y) (ξ : Measure V) (γ : Measure D)
    [SFinite μ] [SFinite θ] [SFinite ξ] [SFinite γ]
    {κ : Measure X} [SFinite κ] {ρ : Measure Z}
    {signal : Y × D → Y} {tape : Y × V → X} {f : X × ℝ → Z}
    (hs : Measurable signal) (ht : Measurable tape) (hf : Measurable f)
    (he : (((θ.prod γ).map signal).prod ξ).map tape = κ)
    (hl : (coin.prod κ).map (fun p => f (p.2,p.1)) = ρ) :
    ((((μ.prod coin).prod θ).prod ξ).prod γ).map (fun z =>
      let y := tape (signal (z.1.1.2,z.2),z.1.2)
      (z.1.1.1.1,f (y,z.1.1.1.2))) = μ.prod ρ := by
  have h := mix_four (μ.prod coin) θ ξ γ hs ht
  rw [he] at h
  let l (p : (A × ℝ) × X) := (p.1.1,f (p.2,p.1.2))
  have hlm : Measurable l := measurable_fst.fst.prodMk
    (hf.comp (measurable_snd.prodMk measurable_fst.snd))
  have h' := congrArg (Measure.map l) h
  have hm : Measurable (fun u : (((A × ℝ) × Y) × V) × D =>
      (u.1.1.1,tape (signal (u.1.1.2,u.2),u.1.2))) :=
    measurable_fst.fst.fst.prodMk (ht.comp
      ((hs.comp (measurable_fst.fst.snd.prodMk measurable_snd)).prodMk measurable_fst.snd))
  rw [Measure.map_map hlm hm] at h'
  refine h'.trans ?_
  exact (group μ coin κ (hf.comp measurable_swap)).trans
    (congrArg (Measure.prod μ) hl)

end Critical.Sampling

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 80000

def replaceAt {j k : ℕ} (t : Fin k) (p : Tape j × Sources j k) : Sources j k :=
  (p.2.1,fun v => if v = t then p.1 else p.2.2 v)

theorem measurable_replaceAt {j k : ℕ} (t : Fin k) :
    Measurable (replaceAt (j := j) t) := by
  refine measurable_snd.fst.prodMk (measurable_pi_lambda _ fun v => ?_)
  by_cases hv : v = t
  · simp only [if_pos hv]
    exact measurable_fst
  · simp only [if_neg hv]
    exact (measurable_pi_apply v).comp measurable_snd.snd

theorem sample_sources {j k : ℕ} (t : Fin k) (ρ : Measure (Sources j k))
    [IsProbabilityMeasure ρ] :
    ∃ f : Tape j × ℝ → Sources j k, Measurable f ∧ (∀ x u, (f (x,u)).2 t = x) ∧
      (Sampling.coin.prod (ρ.map (fun v => v.2 t))).map (fun p => f (p.2,p.1)) = ρ := by
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : StandardBorelSpace FieldSample := inferInstance
  letI : StandardBorelSpace (Tape j) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace (Fin k → Tape j) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace (Sources j k) := StandardBorelSpace.prod
  refine Sampling.conditional_section ρ (g := fun v => v.2 t)
    ((measurable_pi_apply t).comp measurable_snd) (measurable_replaceAt t) ?_ ?_
  · intro x y
    exact if_pos rfl
  · intro y
    refine Prod.ext ?_ ?_
    · rfl
    funext v
    by_cases h : v = t
    · subst v
      exact if_pos rfl
    · exact if_neg h

def assemble {j k : ℕ} (f : Tape j × ℝ → Sources j k)
    (p : Draw k × Tape j) : World j k := (p.1.1.1,f (p.2,p.1.1.2))

theorem measurable_assemble {j k : ℕ} {f : Tape j × ℝ → Sources j k}
    (hf : Measurable f) : Measurable (assemble f) :=
  measurable_fst.fst.fst.prodMk (hf.comp (measurable_snd.prodMk measurable_fst.fst.snd))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar

theorem draw_world (hw : 0 < w) (hr : 0 < R) (n : ℝ) :
    let k := (r.tiles j).n
    let μ := drawLaw W φ i z k hp R w
    let v := ((‖direction z R w‖^2)⁻¹).toNNReal
    ∃ f : Tape j × ℝ → Sources j k, Measurable f ∧ (∀ x u, (f (x,u)).2 t = x) ∧
      ((μ.prod (Seed.product P : Measure (ℕ → Ω))).prod (gaussianReal 0 v)).map
        (fun a =>
          let y := m.splice W r j (addLine φ i.positive z R w (a.1.1.2,a.2),a.1.2)
          assemble f (a.1.1,y)) = (m.world W φ i r j n hp).val := by
  intro k μ v
  let ρ := m.arrayLaw W φ i r j n
  haveI : IsProbabilityMeasure ρ := m.array_probability W φ i r j n
  obtain ⟨f,hf,hg,hl⟩ := sample_sources t ρ
  refine ⟨f,hf,hg,?_⟩
  let g (v : Sources j k) := v.2 t
  have hgm : Measurable g := (measurable_pi_apply t).comp measurable_snd
  have ha : Measurable (addLine φ i.positive z R w) :=
    measurable_fst.add ((Complex.continuous_ofReal.measurable.comp measurable_snd).smul measurable_const)
  let γ := gaussianReal 0 v
  let ξ := (Seed.product P : Measure (ℕ → Ω))
  have he : ((((restLaw W φ i z R w).prod γ).map
      (addLine φ i.positive z R w)).prod ξ).map (m.splice W r j) = ρ.map g := by
    rw [show ((restLaw W φ i z R w).prod γ).map
      (addLine φ i.positive z R w) = (P : Measure Ω).map (φ.sample W i.ε)
        from sampling W φ z i.positive hw hr]
    refine (m.raw_split W φ i r j).symm.trans ?_
    unfold ρ arrayLaw
    rw [Measure.map_map hgm (m.measurable_array W φ i r j n)]
    exact (m.raw_law W φ i r j).trans (m.refresh_law W φ i r j t n).symm
  let α := (maskLaw k hp : Measure (Cells.Mask k))
  haveI : SFinite (ρ.map g) :=
    @probability_sfinite _ _ _ (isProbabilityMeasure_map hgm.aemeasurable)
  exact Sampling.full α (restLaw W φ i z R w) ξ γ ha (m.measurable_splice W r j) hf he hl

end Critical.Shield.Method

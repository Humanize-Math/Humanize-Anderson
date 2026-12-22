import Critical.LocalMaskSupply

/-! Independence of the two complete regional histories, including all
auxiliary fields. Disjointness is imposed after mollifier enlargement. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

private theorem independent_histories {D Z A B : Type} [Fintype D]
    [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Z} [IsProbabilityMeasure μ] {f : D → Z → FieldSample}
    (hf : ∀ i, Measurable (f i)) (hh : iIndepFun f μ)
    {p : FieldSample → A} {q : FieldSample → B} (hp : Measurable p) (hq : Measurable q)
    (hi : ∀ i, IndepFun p q (μ.map (f i))) :
    IndepFun (fun ω i => p (f i ω)) (fun ω i => q (f i ω)) μ := by
  let g (i : D) (ω : Z) := p (f i ω)
  let h (i : D) (ω : Z) := q (f i ω)
  let u (i : D) (ω : Z) := (g i ω, h i ω)
  have hg (i : D) : Measurable (g i) := hp.comp (hf i)
  have hk (i : D) : Measurable (h i) := hq.comp (hf i)
  have hu (i : D) : Measurable (u i) := (hg i).prodMk (hk i)
  have hi' (i : D) : μ.map (u i) = (μ.map (g i)).prod (μ.map (h i)) := by
    haveI : IsProbabilityMeasure (μ.map (f i)) := isProbabilityMeasure_map (hf i).aemeasurable
    have H := (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hq.aemeasurable).mp (hi i)
    rw [Measure.map_map (hp.prodMk hq) (hf i),Measure.map_map hp (hf i),
      Measure.map_map hq (hf i)] at H
    exact H
  have H := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hu i).aemeasurable)).mp
    (hh.comp (fun _ x => (p x,q x)) (fun _ => hp.prodMk hq))
  have H₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hg i).aemeasurable)).mp
    (hh.comp (fun _ => p) (fun _ => hp))
  have H₂ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hk i).aemeasurable)).mp
    (hh.comp (fun _ => q) (fun _ => hq))
  letI (i : D) : IsProbabilityMeasure (μ.map (g i)) := isProbabilityMeasure_map (hg i).aemeasurable
  letI (i : D) : IsProbabilityMeasure (μ.map (h i)) := isProbabilityMeasure_map (hk i).aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B D
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_lambda _ hg).aemeasurable (measurable_pi_lambda _ hk).aemeasurable).mpr
  change μ.map (e ∘ fun ω i => u i ω) = _
  rw [← Measure.map_map e.measurable (measurable_pi_lambda _ hu),H,H₁,H₂]
  simp_rw [hi']
  exact (measurePreserving_arrowProdEquivProdArrow A B D
    (fun i => μ.map (g i)) (fun i => μ.map (h i))).map_eq

def part (E : Set UnitTorus) (f : FieldSample) : RegionalNoiseSample E :=
  ⟨fun z => (f z).re,Complex.continuous_re.comp (f.continuous.comp continuous_subtype_val)⟩

theorem part_measurable (E : Set UnitTorus) : Measurable (part E) := by
  let R : C(ℂ,ℝ) := ⟨Complex.re,Complex.continuous_re⟩
  let e : C(E,UnitTorus) := ⟨Subtype.val,continuous_subtype_val⟩
  exact ((ContinuousMap.continuous_postcomp (X := E) R).comp
    (ContinuousMap.continuous_precomp (Z := ℂ) e)).measurable

def parts {d : ℕ} (E : Set UnitTorus) (f : Fin d → FieldSample) :=
  fun i => part E (f i)

theorem parts_measurable {d : ℕ} (E : Set UnitTorus) : Measurable (parts (d := d) E) :=
  measurable_pi_lambda _ fun i => (part_measurable E).comp (measurable_pi_apply i)

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

private theorem pair_local {ε : ℝ} (hε : 0 < ε) (x y : UnitTorus) {R : ℝ} (hr : 0 ≤ R)
    (hd : Disjoint (testing (R + ε * φ.radius) x) (testing (R + ε * φ.radius) y)) :
    IndepFun (part (testing R x)) (part (testing R y)) ((P : Measure Ω).map (φ.sample W ε)) := by
  let p := part (testing R x)
  let q := part (testing R y)
  have hp : Measurable p := part_measurable _
  have hq : Measurable q := part_measurable _
  have hf := φ.measurable_sample W ε
  haveI : IsProbabilityMeasure ((P : Measure Ω).map (φ.sample W ε)) :=
    isProbabilityMeasure_map hf.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hq.aemeasurable,
    Measure.map_map (hp.prodMk hq) hf,Measure.map_map hp hf,Measure.map_map hq hf]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hp.comp hf).aemeasurable
    (hq.comp hf).aemeasurable).mp
    (φ.indepFun_regionalSample W hε x y hr hr hd)

def padding (j : ℕ) :=
  max (i.ε*φ.radius) (Real.sqrt (r.t (j+1))*m.d.φ.radius)

theorem parts_independent (j : ℕ) (hj : j < r.k) (x y : UnitTorus)
    {R : ℝ} (hr : 0 ≤ R)
    (hd : 2*(R + m.padding φ i r j) < dist x y) :
    IndepFun (fun ω => parts (testing R x) (m.data W φ i r j ω))
      (fun ω => parts (testing R y) (m.data W φ i r j ω)) (supply P) := by
  have hdis {p : ℝ} (hp : p ≤ m.padding φ i r j) :
      Disjoint (testing (R+p) x) (testing (R+p) y) := by
    refine Set.disjoint_left.mpr fun z hx hy => ?_
    change dist z x ≤ R+p at hx
    change dist z y ≤ R+p at hy
    linarith only [dist_triangle x z y,dist_comm x z,hx,hy,hp,hd]
  apply independent_histories (fun _ => m.entry_measurable W φ i r _)
    (m.independent_entries W φ i r j) (part_measurable _) (part_measurable _)
  rintro ⟨k,hk⟩
  cases k with
  | zero =>
    rw [m.entry_law_zero]
    exact pair_local W φ i.positive x y hr (hdis (le_max_left _ _))
  | succ k =>
    rw [m.entry_law_succ]
    exact pair_local W m.d.φ (Real.sqrt_pos.mpr (r.pos _)) x y hr
      (hdis ((mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (r.increasing (show k+1 ≤ j+1 by omega) hj))
        m.d.φ.radius_nonneg).trans (le_max_right _ _)))

end Method
end Critical.Shield

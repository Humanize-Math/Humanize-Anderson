import Critical.TangentThirdDisjoint

noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : ℕ → UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : ℕ → Cutoff) {j : ℕ} {ε : ℕ → ℝ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

theorem mixed_three (hj : j < r.k) (x y z : UnitTorus) (hr : 0 ≤ R)
    (hu : ∀ n, m.padding (φ n) (i n) r j ≤ D) (hd : 2*(R+D) < dist x y) (hd' : 2*(R+D) < dist x z) :
    IndepFun (restriction (testing R x) ∘ mixed W φ m r i j)
      (fun u => (restriction (testing R y) (mixed W φ m r i j u),
        restriction (testing R z) (mixed W φ m r i j u))) μ := by
  let f (l : Fin (j+2)) (ω : ℕ → Ω) := ω l.val
  let g (l : Fin (j+2)) (z : Ω) (n : ℕ) :=
    (m.probeAt (φ n) l.val).sample W (scaleAt (i n) r l.val) z
  let p (x : UnitTorus) (u : ℕ → FieldSample) := fun n => part (testing R x) (u n)
  have hg (l) : Measurable (g l) :=
    measurable_pi_lambda _ (fun n => (m.probeAt (φ n) l.val).measurable_sample _ _)
  have hf : iIndepFun f μ := (Seed.projections_independent P).precomp Fin.val_injective
  let F (l) := g l ∘ f l
  have hm (l) : Measurable (F l) := (hg l).comp (measurable_pi_apply _)
  have hp (x) : Measurable (p x) :=
    measurable_pi_lambda _ fun n => (part_measurable _).comp (measurable_pi_apply n)
  let q (u) := (p y u,p z u)
  have hq : Measurable q := (hp y).prodMk (hp z)
  have hhi (l) : IndepFun (p x) q ((μ).map (F l)) := by
    unfold F
    rw [← Measure.map_map (hg l) (Seed.projection P l.val).measurable,
      (Seed.projection P l.val).map_eq]
    letI : IsProbabilityMeasure ((P : Measure Ω).map (g l)) := isProbabilityMeasure_map (hg l).aemeasurable
    rw [indepFun_iff_map_prod_eq_prod_map_map (hp x).aemeasurable hq.aemeasurable,
      Measure.map_map ((hp x).prodMk hq) (hg l),
      Measure.map_map (hp x) (hg l),Measure.map_map hq (hg l)]
    exact (indepFun_iff_map_prod_eq_prod_map_map ((hp x).comp (hg l)).aemeasurable
      (hq.comp (hg l)).aemeasurable).mp
      (regional_three W (fun n => m.probeAt (φ n) l.val) (fun n => scaleAt_pos (i n) r l.val) x y z hr
        (fun n => (m.scaleAt_bound (φ n) (i n) r j hj l).trans (hu n)) hd hd')
  have hi := independent_paths hm (hf.comp g hg) (hp x) hq hhi
  have he (x) : (fun z l => p x (F l z)) =ᵐ[μ]
      restriction (testing R x) ∘ mixed W φ m r i j := by
    filter_upwards [mixed_raw W φ m r i j] with z hz
    rw [Function.comp_apply,funext hz]
    rfl
  let Q : (Fin (j+2) → (ℕ → RegionalNoiseSample (testing R y)) ×
      (ℕ → RegionalNoiseSample (testing R z))) →
      (Fin (j+2) → ℕ → RegionalNoiseSample (testing R y)) ×
      (Fin (j+2) → ℕ → RegionalNoiseSample (testing R z)) :=
    fun d => (fun l => (d l).1,fun l => (d l).2)
  have hQ : Measurable Q := (measurable_pi_lambda _ fun l => (measurable_pi_apply l).fst).prodMk
    (measurable_pi_lambda _ fun l => (measurable_pi_apply l).snd)
  refine (hi.comp measurable_id hQ).congr (he x) ?_
  filter_upwards [he y,he z] with u hy hz
  exact Prod.ext hy hz

end Critical.Shield.Method.Paths

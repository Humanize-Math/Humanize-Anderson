import Critical.JointWorld

/-! The signed change of an arbitrary integrable masked observation is
an expectation under the simultaneous refresh law. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 80000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (j : ℕ) (t : Fin (r.tiles j).n) (n : ℝ)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)

theorem world_mean (H : Cells.Mask (r.tiles j).n → Tape j → ℝ)
    (hH : ∀ x, Measurable (H x))
    (hi : ∀ x, Integrable (fun ω => H x (m.data W φ i r j ω)) (supply P)) :
    (∫ z, H z.1 (z.2.2 t) ∂(m.world W φ i r j n hp).val) =
      Cells.mean (fun x => ∫ ω, H x (m.data W φ i r j ω) ∂supply P) p₀ := by
  let g (z : Sources j (r.tiles j).n) := z.2 t
  have hg : Measurable g := (measurable_pi_apply t).comp measurable_snd
  have hl : (m.arrayLaw W φ i r j n).map g = (supply P).map (m.data W φ i r j) := by
    rw [arrayLaw,Measure.map_map hg (m.measurable_array W φ i r j n)]
    exact m.refresh_law W φ i r j t n
  let F (x : Cells.Mask (r.tiles j).n) := H x ∘ g
  have hm (x) : Measurable (F x) := (hH x).comp hg
  have hi' (x) : Integrable (F x) (m.arrayLaw W φ i r j n) := by
    apply (integrable_map_measure (hH x).aestronglyMeasurable hg.aemeasurable).mp
    rw [hl]
    exact (integrable_map_measure (hH x).aestronglyMeasurable
      (m.data_measurable W φ i r j).aemeasurable).mpr (hi x)
  haveI := m.array_sfinite W φ i r j n
  change (∫ z, Function.uncurry F z ∂(maskLaw (r.tiles j).n hp : Measure (Cells.Mask (r.tiles j).n)).prod
    (m.arrayLaw W φ i r j n)) = _
  rw [maskLaw_prod,(Seed.mixed hp hm hi').2]
  apply congrArg (fun f => Cells.mean f p₀)
  funext x
  change (∫ z, H x (g z) ∂m.arrayLaw W φ i r j n) = _
  rw [← integral_map hg.aemeasurable (hH x).aestronglyMeasurable,hl,
    integral_map (m.data_measurable W φ i r j).aemeasurable (hH x).aestronglyMeasurable]

theorem world_difference (H : Cells.Mask (r.tiles j).n → Tape j → ℝ)
    (hH : ∀ x, Measurable (H x))
    (hi : ∀ x, Integrable (fun ω => H x (m.data W φ i r j ω)) (supply P)) :
    (∫ z, H (Function.update z.1 t true) (z.2.2 t) -
        H (Function.update z.1 t false) (z.2.2 t) ∂(m.world W φ i r j n hp).val) =
      Cells.mean (Cells.difference (fun x => ∫ ω, H x (m.data W φ i r j ω) ∂supply P) t) p₀ := by
  let F (x : Cells.Mask (r.tiles j).n) (y : Tape j) :=
    H (Function.update x t true) y - H (Function.update x t false) y
  refine (m.world_mean W φ i r j t n hp F (fun _ => (hH _).sub (hH _))
    (fun _ => (hi _).sub (hi _))).trans ?_
  apply congrArg (fun f => Cells.mean f p₀)
  funext x
  exact integral_sub (hi _) (hi _)

end Critical.Shield.Method

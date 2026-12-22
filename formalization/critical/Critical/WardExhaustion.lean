import Critical.WardBound

/-! Spectral exhaustion of the mean and of the centered L²
distance from a fixed physical test. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return FirstContact PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {C : ℝ} {i : Cutoff} {Z : KineticMatrix}

local notation "μ" => (P : Measure Ω)
namespace Exhaustion
variable {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Filter.IsCountablyGenerated (atTop : Filter ι)]
    {U A : Ω → ℂ} {F : ι → Ω → ℂ} {H : Ω → ℝ}

structure Dominated (P : ProbabilityMeasure Ω) (F : ι → Ω → ℂ) (A : Ω → ℂ)
    (H : Ω → ℝ) : Prop where
  integrable : ∀ s, Integrable (F s) (P : Measure Ω)
  limit : ∀ z, Tendsto (fun s => F s z) atTop (𝓝 (A z))
  bound : ∀ s z, ‖F s z‖ ≤ H z
  first : Integrable H (P : Measure Ω)
  second : Integrable (fun z => H z ^ 2) (P : Measure Ω)

omit [Nonempty ι] [IsDirected ι (· ≤ ·)] in
theorem Dominated.mean (h : Dominated P F A H) :
    Tendsto (fun s => ∫ z, F s z ∂μ) atTop (𝓝 (∫ z, A z ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence H
    (.of_forall fun s => (h.integrable s).aestronglyMeasurable)
    (.of_forall fun s => .of_forall (h.bound s)) h.first (.of_forall h.limit)

theorem Dominated.int (h : Dominated P F A H) : Integrable A μ := by
  refine h.first.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun s => (h.integrable s).aestronglyMeasurable) (.of_forall h.limit)) ?_
  exact .of_forall fun z => le_of_tendsto' (h.limit z).norm fun s => h.bound s z

theorem point (x y m : ℂ) {a b : ℝ} (hy : ‖y‖ ≤ a) (hm : ‖m‖ ≤ b) :
    ‖‖x-(y-m)‖^2‖ ≤ 4*‖x‖^2+4*a^2+4*b^2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have he := (norm_sub_le x (y-m)).trans (add_le_add_left
    ((norm_sub_le y m).trans (add_le_add hy hm)) _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  linarith only [hh,sq_nonneg (‖x‖-a),sq_nonneg (‖x‖-b),sq_nonneg (a-b),
    sq_nonneg ‖x‖,sq_nonneg a,sq_nonneg b]

omit [Nonempty ι] [IsDirected ι (· ≤ ·)] in
theorem Dominated.distance (h : Dominated P F A H)
    (hu : Integrable U μ) (hv : Integrable (fun z => ‖U z‖^2) μ) :
    (∀ s, Integrable (fun z => ‖U z-centeredRead P (F s) z‖^2) μ) ∧
    Tendsto (fun s => ∫ z, ‖U z-centeredRead P (F s) z‖^2 ∂μ) atTop
      (𝓝 (∫ z, ‖U z-centeredRead P A z‖^2 ∂μ)) := by
  let D := fun z => 4*‖U z‖^2 + 4*H z^2 + 4*(∫ y, H y ∂μ)^2
  have hd : Integrable D μ := ((hv.const_mul 4).add (h.second.const_mul 4)).add
    (integrable_const _)
  have hb (s : ι) : ‖∫ y, F s y ∂μ‖ ≤ ∫ y, H y ∂μ :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (h.integrable s).norm h.first (h.bound s))
  have hi (s : ι) : Integrable (fun z => ‖U z-centeredRead P (F s) z‖^2) μ := by
    refine hd.mono' ?_ (.of_forall fun z => point _ _ _ (h.bound s z) (hb s))
    exact (hu.sub ((h.integrable s).sub (integrable_const _))).norm.aestronglyMeasurable.pow 2
  refine ⟨hi,tendsto_integral_filter_of_dominated_convergence D
    (.of_forall fun s => (hi s).aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun z => point _ _ _ (h.bound s z) (hb s)) hd ?_⟩
  exact .of_forall fun z => ((tendsto_const_nhds.sub ((h.limit z).sub h.mean)).norm.pow 2)

end Exhaustion
end Critical.Trajectory

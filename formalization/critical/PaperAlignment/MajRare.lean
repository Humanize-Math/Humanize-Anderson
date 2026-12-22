import PaperAlignment.MajSeries

/-! The exceptional probability is tested separately for each
one of the deterministic balls. The target may be vector-valued. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))

variable {E : Set (ℕ → Ω)} {δ ε : ℝ} {H : Type*} [NormedAddCommGroup H]

theorem projected_moment (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : ℝ) (hm : Measurable F) :
    moment ν p (fun z => F (project W z)) = moment (tapeLaw W) p F := by
  unfold moment tapeLaw
  rw [integral_map (project_meas W).aemeasurable (hm.pow_const p).aestronglyMeasurable]

theorem BallSeries.rare (h : BallSeries W π ρ p F a b r Y R)
    (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hE : MeasurableSet E)
    {X : (ℕ → Ω) → H} (hm : Measurable (fun z => ‖X z‖))
    (hx : ∀ᵐ z ∂ν, ‖X z‖ ≤ F (project W z))
    (he : ∀ u, (ν).real {z | δ < ((ν)[E.indicator (fun _ => (1:ℝ)) |
      (rawInfo W (Metric.closedBall u ρ)).space]) z} ≤ ε) :
    moment ν p (E.indicator (fun z => ‖X z‖)) ≤ δ^(1/p)*a + ε^(1/(2*p))*b + r := by
  let Z (t : Λ) (z : ℕ → Ω) := Y t (project W z)
  let S z := R (project W z)
  have hy : Measurable (Function.uncurry Z) :=
    h.joint.comp (measurable_fst.prodMk ((project_meas W).comp measurable_snd))
  have hi (t : Λ) : Integrable (fun z => Z t z ^ p) ν :=
    ((project_law W).integrable_comp (h.first t).1).mpr (h.first t)
  have hj (t : Λ) : Integrable (fun z => Z t z ^ (2*p)) ν :=
    ((project_law W).integrable_comp (h.second t).1).mpr (h.second t)
  have hr : Integrable (fun z => S z ^ p) ν :=
    ((project_law W).integrable_comp h.error_int.1).mpr h.error_int
  have ha (q : ℝ) : (fun t => moment ν q (Z t)) = (fun t => moment μ q (Y t)) := by
    funext t
    exact projected_moment W q (h.joint.comp measurable_prodMk_left)
  have hh : ∀ᵐ z ∂ν, ‖X z‖ ≤ (∫ t, Z t z ∂π) + S z :=
    (hx.and ((project_law W).quasiMeasurePreserving.ae h.major)).mono fun _ hz => hz.1.trans hz.2
  have hb : Integrable (fun t => moment ν p (Z t)) π := (ha p).symm ▸ h.int_a
  have hc : Integrable (fun z => ‖X z‖ ^ p) ν :=
    dominated_power (by linarith : 1 < p) hm (fun _ => norm_nonneg _) hy
      (fun _ _ => h.nonneg _ _) hi (h.error.comp (project_meas W))
      (fun _ => h.error_nn _) hr hb hh
  choose x hu using h.ball
  refine restricted (m := fun t => (rawInfo W (Metric.closedBall (x t) ρ)).space)
    hp hδ hε hE hm (fun _ => norm_nonneg _) hc hy (fun _ _ => h.nonneg _ _) hi hj
    (h.error.comp (project_meas W)) (fun _ => h.error_nn _) hr hb ?_ ?_ ?_ ?_ hh
    (fun _ => (rawInfo W _).le) (fun t => (hu t).raw W
      (h.joint.comp measurable_prodMk_left)) (fun t => he _)
  · rw [ha]
    exact h.int_b
  · rw [ha]
    exact h.bound_a
  · rw [ha]
    exact h.bound_b
  · exact (projected_moment W p h.error).trans_le h.bound_r

#print axioms BallSeries.rare
end Critical.Majorant
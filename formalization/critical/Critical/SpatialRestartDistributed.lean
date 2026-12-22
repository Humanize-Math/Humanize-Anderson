import Critical.SpatialRestartSlots

noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartDistributedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω Γ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [mΓ : MeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {ρ a b r e : ℝ} {Y : Γ → (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {W}


/-- Conditional smoothing performed separately at each leg can be
integrated against an arbitrary probability distribution of legs.
The residual does not acquire a factor for the number of windows. -/
theorem Slotted.distributed (h : Slotted W ρ a b r Y) (π : ProbabilityMeasure Γ) (he : 0 ≤ e) :
    ∃ (F : Tape → ℝ) (Q : (ℕ → Ω) → ℝ), RawMajor W ρ 128 F a b e ∧
      Bound ν₀ 128 Q r ∧ ∀ᵐ z ∂ν₀, (∫ t, ‖Y t z‖ ∂(π : Measure Γ)) ≤
        ‖F (project W z)‖ + ‖Q z‖ := by
  obtain ⟨G,hm,hl,ha,hb,hc⟩ := h.saved
  let μ := (π : Measure Γ)
  let F (z : Tape) := ∫ t, ‖G t z‖ ∂μ
  let C (z : (ℕ → Ω) × Γ) := Y z.2 z.1 - G z.2 (project W z.1)
  have hF : Measurable F :=
    ((hm.comp measurable_swap).norm.stronglyMeasurable.integral_prod_right').measurable
  have hC : Measurable C := (h.joint.comp measurable_swap).sub
    (hm.comp (measurable_snd.prodMk ((project_meas W).comp measurable_fst)))
  obtain ⟨t⟩ := π.nonempty
  have hd := Bound.sections (ρ:=μ) (by decide : (128:ℕ) ≠ 0) (hc t).pos
    hC.aestronglyMeasurable hc
  refine ⟨F,_,?_,hd.norm.avg (by decide),?_⟩
  · refine ⟨hF,(ha t).pos,Γ,mΓ,π,fun t z => ‖G t z‖,fun _ => 0,measurable_const,hm.norm,
      fun _ _ => norm_nonneg _,?_,fun t => (ha t).norm,fun t => (hb t).norm,
      Bound.zero.mono he,?_⟩
    · exact fun t => ⟨h.center (h.key t),fun x y hx => congrArg norm (hl t x y hx)⟩
    filter_upwards with z
    unfold F
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),norm_zero,add_zero]
  have hi := Bound.sections (ρ:=μ) (by decide : (128:ℕ) ≠ 0) (h.low t).pos
    (h.joint.comp measurable_swap).aestronglyMeasurable h.low
  filter_upwards [(hi.integral (by decide)).prod_right_ae,(hd.integral (by decide)).prod_right_ae]
    with z hz hu
  have hy : Integrable (fun t => Y t z) μ := hz
  have hG : Integrable (fun t => G t (project W z)) μ := by
    have hu' : Integrable (fun t => Y t z - G t (project W z)) μ := hu
    convert hy.sub hu' using 1
    funext w
    simp only [Pi.sub_apply,sub_sub_cancel]
  refine le_trans ?_ (add_le_add (le_abs_self _) (le_abs_self _))
  unfold F
  rw [←integral_add hG.norm hu.norm]
  apply integral_mono hy.norm (hG.norm.add hu.norm)
  intro w
  have hh := norm_add_le (G w (project W z)) (Y w z - G w (project W z))
  rwa [add_sub_cancel] at hh

end Critical.Tangent.Even.Pieces

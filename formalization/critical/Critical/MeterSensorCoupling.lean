import Critical.TangentSlotAvg

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 420000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → E} {Y : α × α → E} {p : ℕ} {a r : ℝ}

omit [CompleteSpace E] in
/-- Jensen's inequality for the conditional refresh. -/
theorem vector_avg (h : Bound (law μ hm) p Y a) (hp : p ≠ 0)
    (hx : AEStronglyMeasurable X μ) (heq : X =ᵐ[μ] fun x => ∫ y, Y (x,y) ∂kernel μ hm x) :
    Bound μ p X a := by
  have hi : Integrable Y (μ ⊗ₘ kernel μ hm) := h.integral hp
  have he : Integrable (fun z => ‖Y z‖ ^ p) (μ ⊗ₘ kernel μ hm) := h.mem.integrable_norm_pow hp
  obtain ⟨hl,hr⟩ := (Measure.integrable_compProd_iff he.1).mp he
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hr
  have hu : ∀ᵐ z ∂μ, ‖X z‖^p ≤ ∫ t, ‖Y (z,t)‖^p ∂kernel μ hm z := by
    filter_upwards [((Measure.integrable_compProd_iff hi.1).mp hi).1,hl,heq] with z hz ht hz'
    rw [hz']
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) p).trans ?_
    exact (convexOn_pow p).map_integral_le (continuous_id.pow p).continuousOn
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hz.norm ht
  have hu' := hr.mono' (hx.norm.pow p)
    (hu.mono fun _ hz => by rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]; exact hz)
  exact Bound.of_moment hp h.pos hx hu' ((integral_mono_ae hu' hr hu).trans
    ((Measure.integral_compProd he).symm.le.trans (h.moment hp)))

theorem vector_saved (h : Bound μ p X a) (hp : p ≠ 0) (hm : m ≤ m₀) :
    Bound μ p (μ[X | m]) a := by
  refine vector_avg (h.lift _ (second μ hm)) hp ?_ (condExp_ae_eq_integral_condExpKernel hm (h.integral hp))
  exact (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable

theorem vector_residual (h : Bound (law μ hm) p (fun z => X z.1 - X z.2) r)
    (hp : p ≠ 0) (hi : Integrable X μ) :
    Bound μ p (fun z => X z - (μ[X | m]) z) r := by
  have hy : Integrable (fun z : α × α => X z.2) (μ ⊗ₘ kernel μ hm) :=
    ((second μ hm).integrable_comp hi.1).mpr hi
  refine vector_avg h hp (hi.1.sub (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable) ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hi,
    ((Measure.integrable_compProd_iff hy.1).mp hy).1] with x hx hx'
  change Integrable X (kernel μ hm x) at hx'
  rw [hx,integral_sub (integrable_const _) hx', integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_smul]
  rfl


omit [NormedSpace ℝ E] [CompleteSpace E] [StandardBorelSpace α] [IsProbabilityMeasure μ] in
theorem squared_norm {D : ℝ} (h : Bound μ 8 X D) :
    Bound μ 4 (fun z => ‖X z‖ ^ 2) (D^2) := by
  refine Bound.of_moment (by decide) (sq_nonneg _) (h.measured.norm.pow 2) ?_ ?_
  · simp only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul]
    exact h.mem.integrable_norm_pow (by decide)
  simp only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul]
  exact h.moment (by decide)

/-- A bounded local representative suffices for all product moments,
with an arbitrarily small extra fourth-moment error. -/
theorem local_bounded [MeasurableSpace E] [BorelSpace E]
    {D : ℝ} (hD : 0 < D) (hx : Bound μ 8 X D) (hr : 0 < r)
    (ht : Capped (law μ hm) 4 (fun z => X z.1 - X z.2) (r/2)) :
    ∃ Z : α → E, Measurable[m] Z ∧ (∀ n : ℕ, MemLp Z n μ) ∧ Capped μ 4 (X-Z) r := by
  let U := μ[X | m]
  let L := D^2/(r/2)
  have hl : 0 < L := by unfold L; positivity
  let S := {z | ‖U z‖ ≤ L}
  have hu : StronglyMeasurable[m] U := stronglyMeasurable_condExp
  have hs : MeasurableSet[m] S := by
    letI : MeasurableSpace α := m
    exact measurableSet_le hu.norm.measurable measurable_const
  have hz : StronglyMeasurable[m] (S.indicator U) := hu.indicator hs
  refine ⟨S.indicator U,hz.measurable,fun n => ?_,?_⟩
  · refine MemLp.of_bound (hz.mono hm).aestronglyMeasurable L (.of_forall fun z => ?_)
    by_cases hz' : z ∈ S
    · rw [indicator_of_mem hz']; exact hz'
    rw [indicator_of_not_mem hz',norm_zero];exact hl.le
  have hu' : Bound μ 8 U D := vector_saved hx (by decide) hm
  have he : Capped μ 4 (fun z => U z - S.indicator U z) (r/2) := by
    refine ((squared_norm hu').capped.weighted (inv_pos.mpr hl).le ?_).mono ?_
    · filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hz' : z ∈ S
      · rw [indicator_of_mem hz',sub_self,norm_zero];positivity
      rw [indicator_of_not_mem hz',sub_zero,←div_eq_inv_mul]
      exact (le_div_iff₀ hl).mpr (by
        rw [sq];exact mul_le_mul_of_nonneg_left (le_of_not_ge (show ¬ ‖U z‖ ≤ L from hz')) (norm_nonneg _))
    exact le_of_eq (by unfold L; field_simp; ring)
  have h₀ : Capped μ 4 (fun z => X z - U z) (r/2) := by
    refine (vector_residual (hm:=hm) (ht.bound ?_) (by decide) (hx.integral (by decide))).capped
    exact (hx.lift _ (first μ hm)).measured.sub (hx.lift _ (second μ hm)).measured
  refine ((h₀.add he (by decide)).major ?_).mono (by linarith)
  filter_upwards with z
  simp only [Pi.sub_apply,sub_add_sub_cancel,le_refl]

end Critical.Tangent.Even.Pieces.Twin

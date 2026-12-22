import Critical.ContactTailPrice

/-! The raw one-point deviation bound suffices at the centered
kernel. The deterministic cutoff controls the expectation on the
exceptional set. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter ShortTest.ShortAt
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F : Ω → UnitTorus × UnitTorus → ℂ} {g H U w : ℝ}

theorem mean_of_tail {f : Ω → ℂ} (hm : Measurable f)
    (hu : 0 ≤ U) (hg : 0 < g) (ht : g ≤ 1) (hh : 1 ≤ H)
    (hb : ∀ z, ‖f z‖ ≤ U)
    (he : (Q : Measure Ω).real {z | H*g*U < ‖f z‖} ≤ g^58) :
    ‖∫ z, f z ∂(Q : Measure Ω)‖ ≤ U ∧ ‖∫ z, f z ∂(Q : Measure Ω)‖ ≤ 2*(H*g*U) := by
  let μ := (Q : Measure Ω)
  let E := {z | H*g*U < ‖f z‖}
  have hm' : MeasurableSet E := measurableSet_lt measurable_const hm.norm
  have hi : Integrable f μ :=
    (integrable_const U).mono' hm.aestronglyMeasurable (.of_forall hb)
  constructor
  · exact (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm
      (integrable_const U) hb).trans_eq (by simp))
  have ha := integrable_const (μ := μ) (H*g*U)
  have hc := (integrable_const (μ := μ) U).indicator hm'
  have h₀ : (∫ z, ‖f z‖ ∂μ) ≤ ∫ z, H*g*U + E.indicator (fun _ => U) z ∂μ := by
    apply integral_mono hi.norm (ha.add hc)
    intro z
    change ‖f z‖ ≤ H*g*U + E.indicator (fun _ => U) z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact (hb z).trans (le_add_of_nonneg_left (mul_nonneg
        (mul_nonneg (zero_le_one.trans hh) hg.le) hu))
    rw [Set.indicator_of_not_mem hz,add_zero]
    exact le_of_not_gt hz
  rw [integral_add ha hc,integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator hm',setIntegral_const,smul_eq_mul] at h₀
  have hs : μ.real E ≤ H*g := he.trans
    ((pow_le_of_le_one hg.le ht (by decide : (58:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left hg.le hh))
  exact (norm_integral_le_integral_norm _).trans
    (h₀.trans (by rw [two_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hu)))

theorem TailRows.center (h : TailRows Q F w g H U)
    (hw : 0 < w) (hu : 0 ≤ U) (hg : 0 < g) (ht : g ≤ 1) (hh : 1 ≤ H)
    (hm : ∀ p, Measurable (fun z => F z p)) :
    TailRows Q (fun z p => F z p - ∫ ω, F ω p ∂(Q : Measure Ω)) w g H (4*U) := by
  have h₀ (p) : 0 ≤ majorant w U p :=
    mul_nonneg (by positivity) (decay_pos hw 16 _ _).le
  have h₁ (p) := mean_of_tail (Q := Q) (hm p) (h₀ p) hg ht hh (fun z => h.cutoff z p)
    (h.exceptional p)
  have h₂ (p) : majorant w (4*U) p = 4*majorant w U p := by unfold majorant; ring
  constructor
  · intro z p
    rw [h₂]
    exact (norm_sub_le _ _).trans ((add_le_add (h.cutoff z p) (h₁ p).1).trans
      (by linarith only [h₀ p]))
  intro p
  apply le_trans _ (h.exceptional p)
  refine measureReal_mono ?_
  intro z hz
  change H*g*majorant w U p < ‖F z p‖
  change H*g*majorant w (4*U) p < ‖F z p - ∫ ω, F ω p ∂(Q : Measure Ω)‖ at hz
  refine lt_of_not_ge fun hle => (not_lt_of_ge ?_) hz
  refine (norm_sub_le _ _).trans ((add_le_add hle (h₁ p).2).trans ?_)
  rw [h₂]
  linarith only [le_trans (norm_nonneg _) hle]

end Critical.Stay.Source

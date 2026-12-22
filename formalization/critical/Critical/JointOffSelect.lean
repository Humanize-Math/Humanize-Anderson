import Critical.JointBallWindow

/-! Selection on a ball event A of exponentially small probability.
An alarm E occupies a subexponential fraction of A. Countably many
exceptions of vanishing relative probability can be removed at once,
without any measurability assumptions on those exceptions. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {L γ : ℕ → ℝ} {H : ℝ} {A E : ℕ → Set Z}

structure Occupied (μ : Measure Z) (L γ : ℕ → ℝ) (H : ℝ)
    (A E : ℕ → Set Z) : Prop where
  length : Tendsto L atTop atTop
  slow : Tendsto γ atTop (𝓝 0)
  large : ∀ n, Real.exp (-H*L n) ≤ μ.real (A n)
  joint : ∀ n, Real.exp (-γ n*L n)*μ.real (A n) ≤ μ.real (A n ∩ E n)

def Small (μ : Measure Z) (A E F : ℕ → Set Z) :=
  Tendsto (fun n => μ.real (A n ∩ F n)/μ.real (A n ∩ E n)) atTop (𝓝 0)

def Cheap (μ : Measure Z) (L : ℕ → ℝ) (H : ℝ) (F : ℕ → Set Z) :=
  ∃ b > H, ∀ᶠ n in atTop, μ.real (F n) ≤ Real.exp (-b*L n)

variable {F G : ℕ → Set Z}

theorem Small.mono (h : Small μ A E F) (hh : ∀ᶠ n in atTop, G n ⊆ F n) :
    Small μ A E G := by
  refine squeeze_zero' (.of_forall fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    (hh.mono fun _ hn => div_le_div_of_nonneg_right
      (measureReal_mono (Set.inter_subset_inter_right _ hn)) measureReal_nonneg) h

omit [IsProbabilityMeasure μ] in
theorem Small.union (h : Small μ A E F) (h' : Small μ A E G) :
    Small μ A E (fun n => F n ∪ G n) := by
  unfold Small at *
  have ht := h.add h'
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg) (fun n => ?_) ht
  simp only [← add_div,Set.inter_union_distrib_left]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg

namespace Occupied
variable (h : Occupied μ L γ H A E)
include h

omit [IsProbabilityMeasure μ] in
theorem pos (n : ℕ) : 0 < μ.real (A n ∩ E n) :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos _) (h.large n)))
    (h.joint n)

omit [IsProbabilityMeasure μ] in
theorem relative {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n in atTop, μ.real (A n ∩ F n) ≤ Real.exp (-c*L n)*μ.real (A n)) :
    Small μ A E F := by
  have ht : Tendsto (fun n => Real.exp (-(c/2*L n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.length.const_mul_atTop (half_pos hc))
  refine squeeze_zero' (.of_forall fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    ?_ ht
  filter_upwards [hf,h.slow.eventually (gt_mem_nhds (half_pos hc)),
    h.length.eventually (eventually_ge_atTop (0:ℝ))] with n hn hg hl
  rw [div_le_iff₀ (h.pos n)]
  refine hn.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.joint n) (Real.exp_pos _).le))
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hg.le hl])) measureReal_nonneg

theorem negligible (hf : Cheap μ L H F) : Small μ A E F := by
  obtain ⟨b,hb,hb'⟩ := hf
  refine h.relative (sub_pos.mpr hb) ?_
  filter_upwards [hb'] with n hn
  refine ((measureReal_mono Set.inter_subset_right).trans hn).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.large n) (Real.exp_pos _).le)
  rw [← Real.exp_add,show -(b-H)*L n+-H*L n = -b*L n by ring]

theorem choose {F : ℕ → ℕ → Set Z} (hf : ∀ j, Small μ A E (F j)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Z), StrictMono ρ ∧ (∀ n, ω n ∈ E (ρ n)) ∧
      ∀ j, ∀ᶠ n in atTop, ω n ∉ F j (ρ n) := by
  have exists_sample (k : ℕ) : ∀ᶠ n in atTop,
      ∃ z ∈ E n, ∀ j ∈ Finset.range k, z ∉ F j n := by
    unfold Small at hf
    have ht := tendsto_finset_sum (Finset.range k) (fun j _ => hf j)
    simp only [Finset.sum_const_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    by_contra! hfail
    have hsub : A n ∩ E n ⊆ ⋃ j ∈ Finset.range k, A n ∩ F j n := by
      rintro z ⟨hz,he⟩
      obtain ⟨j,hj,hf⟩ := hfail z he
      exact Set.mem_iUnion₂.mpr ⟨j,hj,hz,hf⟩
    rw [← Finset.sum_div,div_lt_one (h.pos n)] at hn
    exact not_lt_of_ge ((measureReal_mono hsub).trans (measureReal_biUnion_finset_le _ _)) hn
  obtain ⟨ρ,hρ,hh⟩ := extraction_forall_of_eventually exists_sample
  choose ω hω hω' using hh
  exact ⟨ρ,ω,hρ,hω,fun j => (eventually_gt_atTop j).mono fun n hn =>
    hω' _ j (Finset.mem_range.mpr hn)⟩

end Occupied
end Critical.Shield.Alarm.OffBall



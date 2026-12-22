import Critical.MeterMomentGap

/-! Continuity of a centred moment for a countable approximation.
The bound used for domination may depend on the chosen strip. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance meterMomentLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {κ K x J B H E : ℝ}


theorem FourthBound.limit {s : Set ℝ} {M : ℝ} {f : ℝ → Z → ℝ} {r : ℕ → ℝ}
    (hm : M ∈ s) (hr : Tendsto r atTop (𝓝[s] M))
    (h : ∀ᶠ n in atTop, FourthBound μ (f (r n)) B)
    (hi : ∀ l ∈ s, Measurable (f l))
    (hb : ∀ l ∈ s, ∀ z, |f l z| ≤ H)
    (hc : ∀ᵐ z ∂μ, ContinuousOn (fun l => f l z) s) :
    FourthBound μ (f M) B := by
  let g (l : ℝ) := ∫ z, f l z ∂μ
  have hh (l) (hl : l ∈ s) : ∀ᵐ z ∂μ, ‖f l z‖ ≤ H :=
    .of_forall fun z => by rw [Real.norm_eq_abs]; exact hb l hl z
  have hg : ContinuousOn g s :=
    continuousOn_of_dominated (bound:=fun _ => H)
      (fun l hl => (hi l hl).aestronglyMeasurable) hh (integrable_const _) hc
  have hm' (l) (hl : l ∈ s) : Measurable (centered μ (f l)) :=
    (hi l hl).sub measurable_const
  have hb' (d : ℕ) (l) (hl : l ∈ s) :
      ∀ᵐ z ∂μ, ‖centered μ (f l) z ^ d‖ ≤ (H+H)^d := by
    have hu : ‖g l‖ ≤ H :=
      (norm_integral_le_of_norm_le (integrable_const H) (hh l hl)).trans_eq (by simp)
    filter_upwards [hh l hl] with z hz
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hz hu)) d
  have hf : ContinuousOn (fun l => ∫ z, centered μ (f l) z ^ 4 ∂μ) s := by
    refine continuousOn_of_dominated (bound:=fun _ => (H+H)^4)
      (fun l hl => ((hm' l hl).pow_const 4).aestronglyMeasurable) (hb' 4) (integrable_const _) ?_
    filter_upwards [hc] with z hz
    exact (hz.sub hg).pow 4
  have hI (d : ℕ) : Integrable (fun z => centered μ (f M) z ^ d) μ :=
    (integrable_const _).mono' ((hm' M hm).pow_const d).aestronglyMeasurable (hb' d M hm)
  exact ⟨(integrable_const H).mono' (hi M hm).aestronglyMeasurable (hh M hm),hI 2,hI 4,
    le_of_tendsto ((hf M hm).tendsto.comp hr) (h.mono fun _ h => h.bound)⟩

end Critical.Shield.Alarm.Mass.Force

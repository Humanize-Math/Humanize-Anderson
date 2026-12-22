import Critical.TangentSlotBill
import Critical.AnnulusEvenExcess
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory Filter Set
set_option maxHeartbeats 240000

variable {α : Type} [m₀ : MeasurableSpace α] {μ : Measure α}
  {ν : Measure (α × α)} [IsProbabilityMeasure ν]
  {E : Set α} {Y T : α → ℝ} {a b c d : ℝ}

/-- The output is controlled on each good pair, while either failed sample
can be paid for using only the two marginals and the next moment. -/
theorem failed_pair (h₁ : MeasurePreserving Prod.fst ν μ)
    (h₂ : MeasurePreserving Prod.snd ν μ)
    (ha : Bound μ 256 Y a) (hb : Bound μ 256 T b)
    (hc : 0 ≤ c) (hE : MeasurableSet E) (hd : μ.real E ≤ Real.exp (-256*d))
    (h : ∀ᵐ z ∂ν, z.1 ∉ E → z.2 ∉ E →
      ‖Y z.1-Y z.2‖ ≤ c*(‖T z.1‖+‖T z.2‖)) :
    Bound ν 128 (fun z => Y z.1-Y z.2) (2*c*b+4*a*Real.exp (-d)) := by
  let G := fun z : α × α => Y z.1 - Y z.2
  have hg : Bound ν 256 G (a+a) :=
    (ha.lift _ h₁).sub (ha.lift _ h₂) (by decide)
  have he {f : α × α → α} (hf : MeasurePreserving f ν μ) :
      Bound ν 128 (fun z => ‖(f ⁻¹' E).indicator G z‖) ((a+a)*Real.exp (-d)) :=
    ((hg.short (f ⁻¹' E) ((hf.measureReal_preimage hE.nullMeasurableSet).trans_le hd)).indicator
      (hf.measurable hE)).norm
  have ht := (((hb.lift _ h₁).norm.add (hb.lift _ h₂).norm (by decide)).limit
    (by decide : 128 ≤ 256)).scale c
  rw [Real.norm_of_nonneg hc] at ht
  have hh := ht.add ((he h₁).add (he h₂) (by decide)) (by decide)
  refine (hh.major hg.measured ?_).mono (by ring_nf;exact le_rfl)
  filter_upwards [h] with z hz
  change ‖G z‖ ≤ ‖c * (‖T z.1‖ + ‖T z.2‖) +
    (‖(Prod.fst ⁻¹' E).indicator G z‖ + ‖(Prod.snd ⁻¹' E).indicator G z‖)‖
  conv_rhs => rw [Real.norm_of_nonneg (by positivity)]
  by_cases h₁' : z.1 ∈ E
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' E from h₁')]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  by_cases h₂' : z.2 ∈ E
  · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' E from h₂')]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  exact (hz h₁' h₂').trans (le_add_of_nonneg_right (by positivity))

end Critical.Tangent.Even.Pieces.Twin

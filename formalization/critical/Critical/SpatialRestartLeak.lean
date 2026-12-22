import Critical.TangentSlotBill
import Critical.AnnulusEvenExcess
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory Filter Set
set_option maxHeartbeats 240000

variable {α : Type} [m₀ : MeasurableSpace α] {μ : Measure α}
  {ν : Measure (α × α)} [IsProbabilityMeasure ν]
  {E : Set α} {Y : α → ℝ} {Q : α × α → ℝ} {a b d : ℝ}

/-- A coupled error that depends on the pair may be used directly, with no
need for a sum of independent single-sample bounds. -/
theorem direct_error (h₁ : MeasurePreserving Prod.fst ν μ)
    (h₂ : MeasurePreserving Prod.snd ν μ)
    (ha : Bound μ 256 Y a) (hb : Bound ν 128 Q b)
     (hE : MeasurableSet E) (hd : μ.real E ≤ Real.exp (-256*d))
    (h : ∀ᵐ z ∂ν, z.1 ∉ E → z.2 ∉ E →
      ‖Y z.1-Y z.2‖ ≤ ‖Q z‖) :
    Bound ν 128 (fun z => Y z.1-Y z.2) (b+4*a*Real.exp (-d)) := by
  let G := fun z : α × α => Y z.1 - Y z.2
  have hg : Bound ν 256 G (a+a) :=
    (ha.lift _ h₁).sub (ha.lift _ h₂) (by decide)
  have he {f : α × α → α} (hf : MeasurePreserving f ν μ) :
      Bound ν 128 (fun z => ‖(f ⁻¹' E).indicator G z‖) ((a+a)*Real.exp (-d)) :=
    ((hg.short (f ⁻¹' E) ((hf.measureReal_preimage hE.nullMeasurableSet).trans_le hd)).indicator
      (hf.measurable hE)).norm
  have hh := hb.norm.add ((he h₁).add (he h₂) (by decide)) (by decide)
  refine (hh.major hg.measured ?_).mono (by ring_nf;exact le_rfl)
  filter_upwards [h] with z hz
  change ‖G z‖ ≤ ‖‖Q z‖ +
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

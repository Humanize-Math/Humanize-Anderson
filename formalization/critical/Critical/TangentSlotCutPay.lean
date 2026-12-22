import Critical.TangentSlotPayment

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory Filter Set
set_option maxHeartbeats 320000

variable {α : Type} [m₀ : MeasurableSpace α] {μ : Measure α}
  {ν : Measure (α × α)} [IsProbabilityMeasure ν]
  {S : Set α} {Y T : α → ℝ} {a b c d t u : ℝ}

theorem paid_cut (h₁ : MeasurePreserving Prod.fst ν μ)
    (h₂ : MeasurePreserving Prod.snd ν μ)
    (hS : MeasurableSet S) (ht : 1 ≤ t)
    (ha : Bound μ 256 (S.indicator Y) a) (hb : Bound μ 256 T b)
    (hc : 0 ≤ c) (hd : μ.real Sᶜ ≤ Real.exp (-256*d))
    (h : ∀ᵐ z ∂ν, z.1 ∈ S → z.2 ∈ S →
      ‖Y z.1-Y z.2‖ ≤ c*(‖T z.1‖+‖T z.2‖))
    (hp : Capped (μ.restrict S) 128 Y (t*u)) :
    let V := fun z => t⁻¹*S.indicator Y z
    Bound μ 128 V u ∧ Bound μ 256 V a ∧
    Bound ν 128 (fun z => V z.1 - V z.2) (2*c*b+4*a*Real.exp (-d)) := by
  intro V
  have he : 0 < t := zero_lt_one.trans_le ht
  have hg := ha.measured.mono_measure (Measure.restrict_le_self (s:=S))
  have hm := hg.congr (((ae_restrict_mem (μ:=μ) hS).mono
    fun z hz => indicator_of_mem hz Y) : S.indicator Y =ᵐ[μ.restrict S] Y)
  have ih := (hp.bound hm).indicator hS
  have h₀ : ∀ᵐ z ∂μ, ‖V z‖ ≤ ‖S.indicator Y z‖ := .of_forall fun z => by
    unfold V
    rw [norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)
  have hV : Bound μ 256 V a := ha.major (ha.measured.const_mul _) h₀
  refine ⟨?_,hV,failed_pair h₁ h₂ hV hb hc hS.compl hd ?_⟩
  · have hh := ih.scale t⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr he.le),inv_mul_cancel_left₀ he.ne'] at hh
    exact hh
  filter_upwards [h] with z hz h₃ h₄
  have hy : z.1 ∈ S := not_not.mp h₃
  have hy' : z.2 ∈ S := not_not.mp h₄
  unfold V
  rw [indicator_of_mem hy,indicator_of_mem hy',←mul_sub,norm_mul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)).trans (hz hy hy')

end Critical.Tangent.Even.Pieces.Twin

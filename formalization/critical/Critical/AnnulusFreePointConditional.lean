import Critical.AnnulusFreeDualTail

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 550000
variable {E : Type*} [NormedAddCommGroup E]
    {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {hm : m ≤ m₀}
    {X : α → E} {r D T : ℝ} {S : Set α}


/-- Conditional averaging of an exactly centred row. Only the unrestricted
readout needs the high moment. The difference on two good copies is charged
at the original order. -/
theorem conditional_row [StandardBorelSpace α] [IsProbabilityMeasure μ]
    {F : α → ℝ} {a B : ℝ} (hm : m ≤ m₀)
    (hi : Integrable F μ) (hc : (∫ z, F z ∂μ) = 0)
    (hx : Bound μ 256 (fun z => F z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : (D+D)*Real.exp (-T) ≤ r)
    (hu : Capped (μ.restrict S) 128 (fun z => F z + a) B)
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 128 (fun v => F v.1 - F v.2) r) :
    Bound μ 128 (μ[F|m]) (2*(B+r)) ∧
    Bound μ 128 (fun z => F z - (μ[F|m]) z) (3*r) := by
  let Y := fun z => F z + a
  have hh : Bound μ 128 Y (B+r) := by
    have hu' := (hu.bound (hx.measured.mono_measure Measure.restrict_le_self)).indicator hs
    have h₁ := (hx.short _ hp).indicator hs.compl
    have hc' : D*Real.exp (-T) ≤ r := (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hx.pos) (Real.exp_pos _).le).trans hcost
    have hh' := hu'.add (h₁.mono hc') (by decide)
    change Bound μ 128 (S.indicator Y + Sᶜ.indicator Y) (B+r) at hh'
    have hsum : S.indicator Y + Sᶜ.indicator Y = Y := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    rwa [hsum] at hh'
  have he : (∫ z, Y z ∂μ) = a := by
    unfold Y
    rw [integral_add hi (integrable_const _),hc,zero_add,integral_const,Measure.real,
      measure_univ,ENNReal.toReal_one,one_smul]
  have hf := (hh.capped.center (by decide))
  rw [he,←two_mul] at hf
  simp only [Y,add_sub_cancel_right] at hf
  refine ⟨saved (hf.bound hi.1) (by decide) hm,?_⟩
  have hd : Capped ((law μ hm).restrict (S ×ˢ S)) 128 (fun v => Y v.1 - Y v.2) r := by
    simpa only [Y,add_sub_add_right_eq_sub] using h
  have hs' := safe_refresh hx hs hp hcost hd
  simp only [add_sub_add_right_eq_sub] at hs'
  exact (residual hs' (by decide) hi).mono (by linarith)

end Critical.Tangent.Even.Pieces.Twin

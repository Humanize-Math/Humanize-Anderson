import PaperAlignment.PowerLensContactSmall
import PaperAlignment.PowerLensCrudeRate

/-! Conditional suppression at exactly the transport order for a term carried by one
    small ball, including an error which is only controlled in L^128. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {α G : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [NormedAddCommGroup G]
  {μ : Measure α} [IsProbabilityMeasure μ]
  {A N Q a b c : ℝ} {S : Set α} {Y V : α → G}

theorem contact_conditional (hA : 0 < A) (hs : MeasurableSet S)
    (he : Cloud.SmallConclusion μ m S A N Q) (hy : Measurable[m] (fun z => ‖Y z‖))
    (ha : Bound μ 128 Y a) (hb : Bound μ 256 Y b) :
    Bound μ 128 (S.indicator Y) (A^(-N/128)*a+Real.exp (-Q*A/256)*b) := by
  have ha₀ := ha.pos
  have hb₀ := hb.pos
  refine ⟨by positivity,ha.measured.indicator hs,?_⟩
  have hp := he.2 (128:ℝ≥0∞) (by norm_num) (by norm_num) _
    hy.stronglyMeasurable (by simpa only [Nat.cast_ofNat] using ha.norm.mem)
  norm_num only [ENNReal.toReal_ofNat,show (2:ℝ≥0∞)*128 = 256 by norm_num,
    show (2:ℝ)*128 = 256 by norm_num] at hp
  rw [← eLpNorm_norm]
  simp_rw [norm_indicator_eq_indicator_norm]
  have hi := ha.norm.upper
  have hj := hb.norm.upper
  norm_num only [Nat.cast_ofNat] at hi hj ⊢
  refine hp.trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  gcongr

theorem contact_estimate (hA : 0 < A) (hs : MeasurableSet S)
    (he : Cloud.SmallConclusion μ m S A N Q) (hy : Measurable[m] (fun z => ‖Y z‖))
    (ha : Bound μ 128 V a) (hb : Bound μ 256 V b)
    (hv : Bound μ 256 (fun z => V z - Y z) c) :
    Bound μ 128 (S.indicator V) (A^(-N/128)*(a+c) + Real.exp (-Q*A/256)*(b+c) + c) := by
  have hw := hv.limit (by decide : 128 ≤ 256)
  have he' : (fun z => V z - (V z - Y z)) = Y := by ext z; abel
  have h₁ := ha.sub hw (by decide)
  have h₂ := hb.sub hv (by decide)
  rw [he'] at h₁ h₂
  have h₃ := contact_conditional hA hs he hy h₁ h₂
  have hl := (hw.mono_measure (Measure.restrict_le_self (s:=S))).indicator hs
  have hl' : (fun z => S.indicator Y z + S.indicator (fun z => V z - Y z) z) = S.indicator V := by
    funext z
    by_cases hz : z ∈ S
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_not_mem hz]
  rw [←hl']
  exact h₃.add hl (by decide)

end Critical.Shield.Method.Vary.Gauge.Board
end


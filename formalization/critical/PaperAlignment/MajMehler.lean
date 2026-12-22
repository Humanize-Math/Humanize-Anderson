import PaperAlignment.MajOU

/-! Conditional RMS on actual scalar or Hilbert observations.
Only the norm of the observation needs a measurable version. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))

variable {H : Type*} [NormedAddCommGroup H] {X : Pieces.Tape → H}

theorem HasSeries.mehler (h : HasSeries W π ρ p (fun z => X (project W z)) a b r)
    (hp : 2 ≤ p) (hm : Measurable (fun x => ‖X x‖)) (t : ℝ) :
    HasSeries W π ρ p
      (fun z => Real.sqrt (∫ d, ‖X (roll t (project W z,d))‖^2 ∂μ)) a b r := by
  obtain ⟨F,Y,R,h,hv⟩ := h
  have hh : ∀ᵐ x ∂μ, ‖X x‖ ≤ F x := by
    exact (ae_map_iff (project_meas W).aemeasurable (measurableSet_le hm h.measured)).mpr hv
  have hx := (h.smaller hm (fun _ => norm_nonneg _) hh).mehler_rms hp t
  refine ⟨_,_,_,hx,.of_forall fun z => ?_⟩
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (norm_nonneg _),le_refl]

#print axioms HasSeries.mehler
end Critical.Majorant
import Critical.AlarmPriorPeel

/-! Appendix A. The ordinary and marked estimates concern the same
physical visits. A retained radius is used only in the first theorem.
The second also covers visits whose cut is still microscopic. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1400000
set_option maxRecDepth 3400

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}

/-- The mean and third moment estimates, the integrated Riccati error,
the variance at the cut, and the integrated marked drift up to the
observation all follow from the prefix estimates. -/
theorem PeelControl.retained_scalars (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (t : Timing v) (step : ∀ n, (v n).Retained) :
    (∃ r : Reference v, ∃ H : ℕ → ℝ, Tendsto H atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ H n ∧ (step n).RandomTerms (coefficient (r.G n)) (H n)) ∧
    MassData step ∧
    (∀ M : ℝ, Tendsto (margin v) atTop (𝓝 M) → 0 < M →
      Tendsto (fun n => length v n * ProbabilityTheory.variance
        (Kernel.constant (step n).effective) (law P : Measure (Space Ω))) atTop
          (𝓝 (Alarm.variance M))) ∧
    Tendsto (fun n => Mark.driftCost (v n)) atTop (𝓝 0) := by
  have ho n := (ha n).1.origin
  obtain ⟨r⟩ := AdmissibleRecord.reference hl (fun n => (ha n).1)
  have a := h.retained_anchors hb d hl ha step
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (r.G n) := by rw [r.symbol n]; rfl
  have mass := a.mass ho hl r.near hs r.clock
  refine ⟨⟨r, Mark.anchored_random a r ho hl⟩, mass,
    fun _ hm hp => Visit.Retained.mass step ho hl hm hp mass, ?_⟩
  obtain ⟨e',u⟩ := h.prefix
  exact Mark.reduce_cost d.profiles ho hl (lt_min e'.top zero_lt_one)
    (min_le_right _ _) e'.rate e'.strength (u.capped hl ha)
    (fun n => Scan.Base.grain (step n))
    (Mark.prefix_limit a r ho hl (h.mixed hb d v hl ha t step))

/-- Full drift and jump costs, and the weighted constant mode, with no
choice of one side of the microscopic cut along the original sequence. -/
theorem PeelControl.marked_clock (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (t : Timing v) :
    Tendsto (fun n => Mark.driftCost (v n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Mark.jumpCost (Scan.full (v n))) atTop (𝓝 0) ∧
    Tendsto (fun n => Mark.multiplier (v n) * Mark.zeroMode (v n) 0) atTop (𝓝 1) := by
  have ho n := (ha n).1.origin
  have hd : Tendsto (fun n => Mark.driftCost (v n)) atTop (𝓝 0) := by
    intro s hs
    by_contra hf
    have bad : ∃ᶠ n in atTop, Mark.driftCost (v n) ∉ s := not_eventually.mp hf
    by_cases hm : ∃ᶠ n in atTop, Mark.driftCost (v n) ∉ s ∧ (v n).site.microscopic
    · obtain ⟨ρ,hr,hρ⟩ := extraction_of_frequently_atTop hm
      let w := v ∘ ρ
      have hw : Tendsto (length w) atTop atTop := hl.comp hr.tendsto_atTop
      have hw' (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (ρ n)
      obtain ⟨e',u⟩ := h.prefix
      have hcost : Tendsto (fun n => Mark.driftCost (w n)) atTop (𝓝 0) := by
        apply Mark.reduce_cost d.profiles (fun n => (hw' n).1.origin) hw
          (lt_min e'.top zero_lt_one) (min_le_right _ _) e'.rate e'.strength
          (u.capped hw hw') (fun n => Scan.Base.micro (hρ n).2)
        simp only [Scan.Base.micro,Mark.previousCost,Finset.range_zero,Finset.sum_empty]
        exact tendsto_const_nhds
      obtain ⟨n,hn⟩ := (hcost.eventually (show ∀ᶠ x in 𝓝 (0:ℝ), x ∈ s from hs)).exists
      exact (hρ n).1 hn
    · obtain ⟨ρ,hr,hρ⟩ := extraction_of_frequently_atTop
        (bad.and_eventually (not_frequently.mp hm))
      let w := v ∘ ρ
      have hw : Tendsto (length w) atTop atTop := hl.comp hr.tendsto_atTop
      have hw' (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (ρ n)
      have hmic (n) : ¬(w n).site.microscopic := fun hi => (hρ n).2 ⟨(hρ n).1,hi⟩
      let step n := Classical.choice (Visit.after_start (v := w n)
        (hw' n).1.origin.regular (hmic n))
      have hcost := (h.retained_scalars hb d hw hw' (restrictTiming t hr) step).2.2.2
      obtain ⟨n,hn⟩ := (hcost.eventually (show ∀ᶠ x in 𝓝 (0:ℝ), x ∈ s from hs)).exists
      exact (hρ n).1 hn
  have hj := Mark.jump_limit ho d.moving hl
  refine ⟨hd,hj,?_⟩
  have h₀ := Mark.initialJ_limit d.profiles d.moving hl (by positivity) hb
    (Boot.size_record hl (fun n => (ha n).1))
  have hsum := hd.add hj
  rw [add_zero] at hsum
  have hdiff : Tendsto (fun n => Mark.multiplier (v n) * Mark.zeroMode (v n) 0 -
      Mark.initialJ (v n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero (fun n => abs_nonneg _) (fun n => Mark.end_control (ho n)) hsum
  simpa only [sub_add_cancel,zero_add] using hdiff.add h₀

end Critical.Shield.Method

import Critical.TransitAgreement

/-! The physical guard suffices for valid interior measurements.
At the upper dyadic point one uses the separately stored matrix
and clock. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitAccessInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (s : Seed.Plan d.s.β)

theorem guarded_valid (u : ℝ) {D : ℝ}
    (ht : ∀ (i : Cutoff) x, Record.Box.InRange d.s.β D i.last (q.record i x i.last)) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ, ∀ l, j ≤ l → l ≤ i.last →
      q.Guard i x l → Method.RecordValid d s (q.point l (q.record i x l)) := by
  let c := (10*s.δ)/256
  have hc : 0 < c := by unfold c; have := s.pos; positivity
  filter_upwards [Guard.range q u s.beta,
    scale_tendsto.eventually (eventually_ge_atTop ((1/c)^2)),
    scale_tendsto.eventually (eventually_ge_atTop (D/c))] with j hj h₁ h₂
  filter_upwards [hj] with i hi
  intro x l hl hf hg
  have hN := scale_pos l
  rcases hf.eq_or_lt with he | hv
  · have hb := (div_le_iff₀ hc).mp (h₂.trans (scale_mono hl))
    have hh : D/scale l ≤ c := (div_le_iff₀ hN).mpr (by rwa [mul_comm])
    subst l
    exact ⟨fun a b => ((ht i x).1 a b).trans hh,(ht i x).2⟩
  obtain ⟨_,h,hg'⟩ := hi x l hl hv hg
  have he : (q.point l (q.record i x l)).i.length = scale l := (q.record i x l).length l
  rw [he] at h hg'
  refine ⟨fun a b => (hg' a b).trans ?_,h⟩
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hN)).mpr
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le (h₁.trans (scale_mono hl)))

end Critical.Trajectory.Chart

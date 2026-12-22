import PaperAlignment.PowerMicroMask

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem T_small_mask_all (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ j < s.grid.k, ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.sqrt (s.grid.t (j+1))/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space (h.alarmCell j i) A N Q := by
  filter_upwards [T_clusters_mask_all W φ β hβ hu N Q] with B hb
  obtain ⟨q,m,hg,hc⟩ := hb
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hc] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨κ,hκ,ho⟩ := hj
  filter_upwards [ho,eventually_ge_atTop (1/κ),eventually_ge_atTop (1:ℝ)] with A ha hk h₀
  intro s x hx ht
  obtain ⟨h,hh⟩ := ha s x hx ht
  refine ⟨h,?_⟩
  intro j hj i y U hU
  refine (hh j hj i y U (hU.trans (Metric.closedBall_subset_closedBall ?_))).2
  have ha := s.pos
  have hp : (1:ℝ) ≤ κ * A^20 := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp (hk.trans (le_self_pow₀ h₀ (by decide)))
  rw [div_le_iff₀ (by positivity)]
  simpa only [one_mul,mul_right_comm κ (A^20)] using
    mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (s.grid.t (j+1)))

end Critical.Shield.Method.Vary.Gauge.Room

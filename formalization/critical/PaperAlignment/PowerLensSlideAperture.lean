import PaperAlignment.PowerLensOpeningResult
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensSlideAperture : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Tangent.Even Tangent.Even.Pieces Alarm.OffBall.Source

theorem activation_sliding (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), Family m → 103 < m.H → q.δ ≤ β →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ N : ℝ, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        (∀ j < s.grid.k, ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (2*Real.sqrt (s.grid.t (j+1))/A^19) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space (h.alarmCell j i) A N Q) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hH : 1 ≤ max 0 Q + 3 := by have := le_max_left 0 Q; linarith
  let d : Spatial.Deep.Depth := ⟨max 0 Q + 3,hH⟩
  have hd := Spatial.Deep.depth_pos d
  filter_upwards [Alarm.OffBall.clipping W φ hd.le,
    eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m b hh hδ
  filter_upwards [all_raw_crop W φ m hb b hd.le hp hT hh hδ hu] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨κ,hκ,ho⟩ := hj
  intro N
  filter_upwards [ho,Cloud.eventual_product hκ N Q,eventually_ge_atTop (2/κ),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((1024/β)^2)] with A hcrop hprod his hone hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro j hj i y U hU
  have hu : U ⊆ Metric.closedBall y (κ*Real.sqrt (s.grid.t (j+1))) := by
    refine hU.trans (Metric.closedBall_subset_closedBall ?_)
    have hA := s.pos
    have hp : (2:ℝ) ≤ κ * A^19 := by
      rw [mul_comm]
      exact (div_le_iff₀ hκ).mp (his.trans (le_self_pow₀ hone (by decide)))
    rw [div_le_iff₀ (by positivity)]
    simpa only [mul_right_comm κ (A^19)] using
      mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (s.grid.t (j+1)))
  have he : MeasurableSet (h.alarmCell j i) := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
  refine hprod (rawInfo W U).le he ?_
  intro F hF
  rw [h.alarmCell_eq]
  exact (hcrop h hx hf j hj i y F (rawInfo_mono hu _ hF)).trans
    (add_le_add le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by change -(max 0 Q + 3) ≤ -(max 0 Q + 2); linarith) s.pos.le)))

end Critical.Shield.Method.Vary.Gauge.Room
end

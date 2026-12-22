import PaperAlignment.PowerMicroCrop
import PaperAlignment.PowerMicroCluster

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

theorem T_clusters_mask_all (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ j < s.grid.k, ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (κ*Real.sqrt (s.grid.t (j+1))) →
          (ν₀).real {z | Real.exp (-Cloud.exponent κ*A) <
            ((Seed.product P : Measure (ℕ → Ω))[(h.alarmCell j i).indicator (fun _ => (1:ℝ))|(rawInfo W U).space]) z}
              ≤ Real.exp (-Q*A) ∧
          Cloud.SmallConclusion ν₀ (rawInfo W U).space (h.alarmCell j i) A N Q := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  have hH : 0 ≤ max 0 Q + 2 := by have := le_max_left 0 Q; linarith
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hH,
    eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  filter_upwards [all_raw_crop W φ m hb b hH hp hT hh hδ hu] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨κ,hκ,ho⟩ := hj
  refine ⟨κ,hκ,?_⟩
  filter_upwards [ho,Cloud.eventual_product hκ N Q,Cloud.eventual_cluster hκ Q,eventually_ge_atTop ((1024/β)^2)]
    with A hcrop hd hc hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro j hj i y U hU
  have he : MeasurableSet (h.alarmCell j i) := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
  have hm := (rawInfo W U).le
  have hs : ∀ F, MeasurableSet[(rawInfo W U).space] F →
        (ν₀).real (h.alarmCell j i ∩ F) ≤ Real.exp (-κ*A)*(ν₀).real F + Real.exp (-(max 0 Q + 2)*A) := by
    intro F hF
    rw [h.alarmCell_eq]
    exact hcrop h hx hf j hj i y F (rawInfo_mono hU _ hF)
  exact ⟨hc hm he hs,hd hm he hs⟩

end Critical.Shield.Method.Vary.Gauge.Room
end

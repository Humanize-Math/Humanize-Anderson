import PaperAlignment.PowerSmallTail
import Critical.AnnulusBallUniform
import Critical.AnnulusBallRadius
import Critical.OriginMaskGrowth
import Critical.SpatialRestartMacroDuty
import Critical.FastGauge
import Critical.ScorePlan
import FixedMass.Talenti

/-! Single input ball bounds for mask and derivative activation on a mesh cell. -/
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem mask_union {β B A:ℝ} {q : Plan β} {m : Method q.setup}
    {s : Gauge W φ m B A} {w : ℝ × Trajectory.Body × Trajectory.Body} (h : s.Room w)
    (j : ℕ) (i : Fin (s.grid.tiles j).n) :
    h.alarmCell j i = {z | ∃ y, (s.grid.tiles j).label y = i ∧
      (h.mask j z y ≠ 0 ∨ ∃ v D, h.maskRate j z v D y ≠ 0)} := by
  rw [h.alarmCell_eq]
  ext z
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,.inl he⟩
  rintro ⟨y,hy,he⟩
  refine ⟨y,hy,?_⟩
  rcases he with he | ⟨v,D,hv⟩
  · exact he
  exact fun h₀ => hv (h.vanishing j z v D y h₀)

theorem T_small_mask (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
        ∃ h : s.Room (-A,x,0),
        ∀ j < s.grid.firstFace (-β*A), s.buffer ≤ κ*Real.sqrt (s.grid.t (j+1)) →
        ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.sqrt (s.grid.t (j+1))/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space (h.alarmCell j i) A N Q := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  have hH : 0 ≤ max 0 Q + 2 := by have := le_max_left 0 Q; linarith
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hH,
    eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (crop_rolling W φ m hb b hH hp hT hh hδ hu)] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨κ,hκ,ho⟩ := hj
  refine ⟨κ,hκ,?_⟩
  filter_upwards [ho,Cloud.eventual_product hκ N Q,eventually_ge_atTop ((1024/β)^2),
    eventually_ge_atTop (1/κ),eventually_ge_atTop (1:ℝ)] with A hcrop hd hlarge hk h₀
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p' : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  have hP : (-A,x,0) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  specialize hcrop s (w:=(-A,x,0)) p'
  rw [show -(-A,x,(0:Trajectory.Body)).1 = A from neg_neg A] at hcrop
  have hc := hcrop s h hP rfl le_rfl (FlatBoard.terminal_duty hf)
  intro j hj hbuf i y U hU
  have he : MeasurableSet (h.alarmCell j i) := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
  refine hd (rawInfo W U).le he ?_
  intro F hF
  rw [h.alarmCell_eq]
  refine hc j hj hbuf i y F (rawInfo_mono (hU.trans (Metric.closedBall_subset_closedBall ?_)) _ hF)
  have hp : (1:ℝ) ≤ κ * A^20 := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp (hk.trans (le_self_pow₀ h₀ (by decide)))
  rw [div_le_iff₀ (by positivity)]
  simpa only [one_mul,mul_right_comm κ (A^20)] using
    mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (s.grid.t (j+1)))

end Critical.Shield.Method.Vary.Gauge.Room

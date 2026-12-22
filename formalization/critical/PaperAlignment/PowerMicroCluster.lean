import PaperAlignment.PowerSmallMask
/-! Raw-input conditional exponential tail at the physical mask cells. -/
noncomputable section
namespace Critical.Shield.Method.Cloud
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option maxHeartbeats 450000

def exponent (κ : ℝ) := min (κ/2) (1/2)

theorem exponent_pos {κ:ℝ} (hκ:0<κ) : 0 < exponent κ :=
  lt_min (by positivity) (by norm_num)

theorem eventual_cluster {κ:ℝ} (hκ:0<κ) (Q:ℝ) :
    ∀ᶠ A in atTop, ∀ {Ω:Type} [m₀:MeasurableSpace Ω] {μ:Measure Ω}
      [IsProbabilityMeasure μ] {m:MeasurableSpace Ω} {E : Set Ω},
      m ≤ m₀ → MeasurableSet[m₀] E →
      (∀ F, MeasurableSet[m] F →
        μ.real (E ∩ F) ≤ Real.exp (-κ*A)*μ.real F + Real.exp (-(max 0 Q + 2)*A)) →
      μ.real {x | Real.exp (-exponent κ*A) < (μ[E.indicator (fun _ => (1:ℝ))|m]) x}
        ≤ Real.exp (-Q*A) := by
  let c := exponent κ
  have hc : 0 < c := exponent_pos hκ
  have h₀ : 2*c ≤ κ := by unfold c exponent;linarith only [min_le_left (κ/2) (1/2)]
  have h₁ : 2*c ≤ 1 := by unfold c exponent;linarith only [min_le_right (κ/2) (1/2)]
  filter_upwards [eventually_ge_atTop (1/c),eventually_gt_atTop (0:ℝ)]
    with A hs ha Ω m₀ μ hμ m E hm hE h
  letI : MeasurableSpace Ω := m₀
  have h₂ : 2 ≤ Real.exp (c*A) := by linarith only [(div_le_iff₀' hc).mp hs,Real.add_one_le_exp (c*A)]
  have he : Real.exp (-κ*A) ≤ Real.exp (-c*A)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h₀ ha.le]
  have hd : Real.exp (-(max 0 Q+2)*A) ≤ Real.exp (-c*A)/2 * Real.exp (-Q*A) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [ha,mul_le_mul_of_nonneg_right (le_max_right 0 Q) ha.le,
      mul_le_mul_of_nonneg_right h₁ ha.le]
  let F := {x | Real.exp (-c*A) < (μ[E.indicator (fun _ => (1:ℝ))|m]) x}
  obtain ⟨hF,h₃⟩ := Alarm.OffBall.conditional (μ:=μ) (a:=Real.exp (-c*A)) hm hE
  rw [inter_comm] at h₃
  have hh := h₃.trans ((h F hF).trans (add_le_add
    (mul_le_mul_of_nonneg_right he measureReal_nonneg) hd))
  change μ.real F ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < Real.exp (-c*A)/2 by positivity)
  linarith only [hh]

end Critical.Shield.Method.Cloud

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

theorem T_clusters_mask (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
        ∃ h : s.Room (-A,x,0),
        ∀ j < s.grid.firstFace (-β*A), s.buffer ≤ κ*Real.sqrt (s.grid.t (j+1)) →
        ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (κ*Real.sqrt (s.grid.t (j+1))) →
          (ν₀).real {z | Real.exp (-Cloud.exponent κ*A) <
            ((Seed.product P : Measure (ℕ → Ω))[(h.alarmCell j i).indicator (fun _ => (1:ℝ))|(rawInfo W U).space]) z} ≤ Real.exp (-Q*A) := by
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
  filter_upwards [ho,Cloud.eventual_cluster hκ Q,eventually_ge_atTop ((1024/β)^2)] with A hcrop hd hlarge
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
  exact hc j hj hbuf i y F (rawInfo_mono hU _ hF)

end Critical.Shield.Method.Vary.Gauge.Room
end

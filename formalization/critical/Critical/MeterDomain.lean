import Critical.RollingViews
import Critical.StripFresh
import Critical.RadialCompareOrigin

/-! A measurement uses a fixed finite grid even on a neighborhood
across a change of integer length. The strict initial bound comes
from the slack in the mass cutoff at the center of the neighborhood. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge
structure Room (s : Gauge W φ m B A) (w : Input) : Prop where
  lo : 1 ≤ -w.1
  hi : -w.1 ≤ A+2
  inside : Inside (-w.1) w.2.1
  principal : ‖kinetic w.2.1‖ ≤ β/256
  clip : s.startTime*(|w.2.1.1-1| + B*Real.exp (2*(-w.1))) ≤ 1/8

private theorem clips_strict (s : Gauge W φ m B A) {x : State}
    (hm : 0 < M) (hu : M ≤ (⌊A⌋₊:ℝ)+1) (hx : |x.1| < 2*Real.exp (2*M)) :
    s.startTime*(|x.1-1|+B*Real.exp (2*M)) < 1/8 := by
  have hb := (s.start 0).hb
  have hc : |x.1-1| < (2+1)*Real.exp (2*M) := by
    have h := abs_sub x.1 1
    rw [abs_one] at h
    linarith only [hx,h,Real.add_one_le_exp (2*M),hm]
  refine (mul_lt_mul_of_pos_left (add_lt_add_right hc (B*Real.exp (2*M))) s.startTime_pos).trans_le ?_
  rw [← add_mul,startTime,micro,record_length]
  have h₀ : Real.exp (-2*((⌊A⌋₊:ℝ)+1)) * Real.exp (2*M) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hu]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2+1+B)*8)]

private theorem room_nhds (s : Gauge W φ m B A)
    (hl : 1 < -w.1) (hu : -w.1 ≤ (⌊A⌋₊:ℝ)+1)
    (hv : w.2.1.2.1 * Real.sqrt (-w.1) ∈ Ioo Real.pi (2*Real.pi))
    (hm : |w.2.1.1| < 2*Real.exp (2*(-w.1)))
    (hk : ‖kinetic w.2.1‖ < β/256) :
    ∀ᶠ u in 𝓝 w, s.Room u := by
  have hs : -w.1 < A+2 := by linarith only [hu,Nat.floor_le s.pos.le]
  have hc := s.clips_strict (zero_lt_one.trans hl) hu hm
  have hl' : Continuous (fun u : Input => -u.1) := by fun_prop
  have hv' : Continuous (fun u : Input => u.2.1.2.1*Real.sqrt (-u.1)) := by fun_prop
  have hm' : Continuous (fun u : Input => |u.2.1.1| - 2*Real.exp (2*(-u.1))) := by fun_prop
  have hk' : Continuous (fun u : Input => ‖kinetic u.2.1‖) := by fun_prop
  have hc' : Continuous
      (fun u : Input => s.startTime*(|u.2.1.1-1| + B*Real.exp (2*(-u.1)))) := by fun_prop
  filter_upwards [hl'.continuousAt.eventually (le_mem_nhds hl),
    hl'.continuousAt.eventually (ge_mem_nhds hs),
    hv'.continuousAt.eventually (Icc_mem_nhds hv.1 hv.2),
    hm'.continuousAt.eventually (ge_mem_nhds (sub_neg.mpr hm)),
    hk'.continuousAt.eventually (ge_mem_nhds hk),
    hc'.continuousAt.eventually (ge_mem_nhds hc)] with u h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,⟨h₃,sub_nonpos.mp h₄,h₅.trans (by linarith only [q.short])⟩,h₅,h₆⟩

theorem rooms (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ {n : ℕ} {L A : ℝ}, ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n → N ≤ A →
      ∀ w : Input, A ≤ -w.1 → Site W φ m B J R N L n w → ∀ᶠ u in 𝓝 w, s.Room u := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (clock_bound W φ q m)
  have he : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨U,hu⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (show 0 < β/256 from div_pos q.beta (by norm_num))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (64*J)] with N hT hU hN hJ
  intro n L A s h₀ hn w hw hs
  obtain ⟨v,l,h⟩ := hs.gauge
  have hm := hn.trans hw
  have hp := v.pos
  have hj : 0 < J := by
    by_contra! h'
    exact (not_lt_of_ge ((div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h' (sq_nonneg _)) (sq_nonneg _)).trans
        (abs_nonneg _))) h.valid.bound
  apply s.room_nhds (hN.trans_le hm) _
    (v.strength_open h.valid (ht _ (hT.trans hm) v h.valid))
    (mass_open hj (hJ.trans_le hm) hp h.valid)
    (h.valid.small.trans_lt (hu _ (hU.trans hm)))
  rw [h₀]
  linarith only [hs.range.1.1]

end Gauge
end Critical.Shield.Method.Vary

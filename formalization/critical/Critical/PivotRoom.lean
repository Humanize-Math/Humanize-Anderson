import Critical.PivotCluster

/-! A single reference mesh works even if the limiting point is
on the boundary of the integer interval or of the mass range. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

namespace NearSite

private theorem room_of_margin (s : Gauge W φ m B A)
    (hl : 1 < -w.1) (hu : -w.1 ≤ (⌊A⌋₊:ℝ)+1)
    (hv : w.2.1.2.1 * Real.sqrt (-w.1) ∈ Ioo Real.pi (2*Real.pi))
    (hm : |w.2.1.1| < 2*Real.exp (2*(-w.1)))
    (hk : ‖kinetic w.2.1‖ < β/256) :
    ∀ᶠ u in 𝓝 w, s.Room u := by
  have hs : -w.1 < A+2 := by linarith only [hu,Nat.floor_le s.pos.le]
  have hc : s.startTime*(|w.2.1.1-1| + B*Real.exp (2*(-w.1))) < 1/8 := by
    have hb := (s.start 0).hb
    have h₁ : |w.2.1.1-1| < (2+1)*Real.exp (2*(-w.1)) := by
      have h := abs_sub w.2.1.1 1
      rw [abs_one] at h
      linarith only [hm,h,Real.add_one_le_exp (2*(-w.1)),hl]
    refine (mul_lt_mul_of_pos_left (add_lt_add_right h₁ _) s.startTime_pos).trans_le ?_
    rw [← add_mul,Gauge.startTime,micro,record_length]
    have h₀ : Real.exp (-2*((⌊A⌋₊:ℝ)+1)) * Real.exp (2*(-w.1)) ≤ 1 := by
      rw [← Real.exp_add,Real.exp_le_one_iff]
      linarith only [hu]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2+1+B)*8)]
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
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J) :
    ∀ᶠ N in atTop, ∀ {R : ℝ} {n : ℕ} {w : Input}, NearSite W φ m B J R N n w →
      ∀ s : Gauge W φ m B (max N (n:ℝ)), ∀ᶠ u in 𝓝 w, s.Room u := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((Gauge.clock_bound W φ q m).and hg)
  have he : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨U,hu⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (show 0 < β/256 from div_pos q.beta (by norm_num))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (64*(2*J))] with N hT hU hN hJ
  intro R n w h s
  have hm := (le_max_left _ _).trans h.bottom
  obtain ⟨hclock,⟨v⟩⟩ := ht _ (hT.trans hm)
  have hh := h.valid (zero_lt_one.trans hN)
  have hk : Loose β (2*J/2) (-w.1) w.2.1 := by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact hh
  have hs := hk.safe (by positivity)
  have hp := v.pos
  refine room_of_margin s (hN.trans_le hm) ?_ (v.strength_open hs (hclock v hs))
    (mass_open (by positivity) (hJ.trans_le hm) hp hs)
    (hs.small.trans_lt (hu _ (hU.trans hm)))
  have hb : -w.1 ≤ (n:ℝ)+1 := by
    refine h.limit (f := fun u => -u.1) (g := fun _ => (n:ℝ)+1) (by fun_prop) continuousAt_const ?_
    intro u L hx
    change -u.1 ≤ (n:ℝ)+1
    linarith only [hx.range.1.1]
  exact hb.trans (add_le_add (Nat.cast_le.mpr (Nat.le_floor (le_max_right _ _))) le_rfl)

end NearSite
end Critical.Shield.Method.Vary

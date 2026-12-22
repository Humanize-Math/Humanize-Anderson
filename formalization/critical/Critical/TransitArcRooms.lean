import Critical.PivotRoom
import Critical.TransitLensRegular

/-! A single reference mesh works even if the limiting point is
on the boundary of the integer interval or of the mass range. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRoomsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Gauge

theorem margin_room (s : Gauge W φ m B A)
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


theorem rooms_of_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J) :
    ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) {w : Input},
      A ≤ -w.1 → -w.1 ≤ (⌊A⌋₊:ℝ)+1 → Trajectory.Body.Safe β J (-w.1) w.2.1 →
        ∀ᶠ u in 𝓝 w, s.Room u := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((Gauge.clock_bound W φ q m).and hg)
  have he : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨U,huge⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (show 0 < β/256 from div_pos q.beta (by norm_num))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (64*J)] with N hT hU hN hJ
  intro g w hw hu hs
  obtain ⟨hclock,⟨v⟩⟩ := ht _ (hT.trans hw)
  exact margin_room g (hN.trans_le hw) hu (v.strength_open hs (hclock v hs))
    (mass_open hj (hJ.trans_le hw) v.pos hs)
    (hs.small.trans_lt (huge _ (hU.trans hw)))

theorem strip_shot (g : Gauge W φ m B A) (hl : -A ≤ y) (hu : y ≤ -β*A) :
    g.Shot y := by
  have hp := g.border g 0 le_rfl (Nat.lt_floor_add_one _).le
  have h₀ : g.grid.logPoint 0 ≤ -A := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    have he := Real.log_le_log (Real.sqrt_pos.mpr (g.grid.pos 0))
      (Real.sqrt_le_sqrt (g.grid.start.trans_le hp.top))
    rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
  have h₁ : g.grid.logPoint g.grid.k = -β*A := final_radius (g.sample 0)
  obtain ⟨he,hf⟩ := g.grid.first_spec (h₀.trans hl) (hu.trans_eq h₁.symm)
  exact ⟨he,hf⟩

end Gauge
end Critical.Shield.Method.Vary

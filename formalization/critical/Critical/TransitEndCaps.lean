import Critical.TransitEndPath
import Critical.AlarmHalfSamples
import Critical.AlarmTiltTravel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndCapsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open MeanPath


variable {u U R T : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

/-- At the microscopic endpoint and at every recorded endpoint use the
same comparison as on the open segments, now on singleton sets of masses. -/
theorem direct_caps
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : 1 ≤ J) (hr : 0 < R) (hJ : Half.threshold φ 2 B R < J-1) (ha : 4*R < T)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hU : 0 < U)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hp : (p.installed f A z J).SinglePath u)
    (hcont : (p.installed f A z J).Continuation φ (Seed.copy W 0) u)
    (hstart : ∀ᶠ i in Cutoff.approach u, (p.installed f A z J).FirstStart φ W d B s m R i)
    (side : p.SideSteps f A z u J R U) :
    (p.installed f A z J).Caps φ W B s m u U J T := by
  let v := p.installed f A z J
  have hseg := v.started_segment φ W d B s m data le_rfl hj hr hJ ha hs
  constructor
  · have hw := (Cutoff.width_tendsto (u := u)).mul_const U
    rw [zero_mul] at hw
    filter_upwards [Seed.sqrt_defect (u := u),
      (v.model φ (Seed.copy W 0)).diverges.eventually hseg,
      Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
      hw.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos s.beta))),
      p.installed_base f A z hf,hstart,hist,b.faces (Seed.copy W 0),Chart.terminal_corridor]
      with i hi h h₁ h₂ hb hu hhist hf' hcorr
    intro a ha'
    have hmass := hb (hhist.some.ready hf')
    let r := v.terminalPoint i (v.plan i).base hcorr hmass
    have hp' : v.Started φ W d B s m R r i.last := by
      simpa only [Chart.Started,r,Chart.terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using hu
    obtain ⟨hl,hh⟩ := i.dyadic h₁
    have he := (h r hl hh.le (v.short_terminal hcorr hmass hi) hp').2 i.last le_rfl hl
    let x := (v.plan i).base+i.width*a
    have hd : |x-r.c| ≤ Real.sqrt (d.s.β/2) := by
      change |(v.plan i).base+i.width*a-(v.plan i).base| ≤ _
      rw [add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
      exact (mul_le_mul_of_nonneg_left ha' i.width_pos.le).trans h₂
    have hm := (he {x} (by rintro _ rfl; exact hd)).2 x rfl
    simpa only [r,Chart.terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using hm
  obtain ⟨C,_,steps⟩ := side
  obtain ⟨j,h₁,h₂,h₃⟩ := (steps.and ((Chart.safe_travel hcont.path.control hU).and
    (p.installed_clock f A z hU hp))).exists
  obtain ⟨t,ht⟩ := eventually_atTop.mp hseg
  filter_upwards [eventually_gt_atTop j,eventually_gt_atTop t] with l hj hl
  filter_upwards [h₁,h₂,h₃,hist,b.faces (Seed.copy W 0),
    Trajectory.Plan.corridor b (Seed.copy W 0) U] with i hi hu hclock hs' hf' hc
  intro a hb n hn
  obtain ⟨htn,hn⟩ := Finset.mem_Ico.mp hn
  cases n with
  | zero => omega
  | succ n =>
    intro x r _
    obtain ⟨hv,hw⟩ := hu a hb (n+1) (Finset.mem_Ico.mpr ⟨by omega,hn⟩)
    have hready := hs'.some.ready hf'
    have hside := hi hready a hb (hc _ hs'.some hready.1 a hb) n (by omega) (by omega) hv hw
    have hc' := hclock a hb (n+1) (by omega) hn.le (fun he => (hn.ne he).elim)
    have hd := (ht n (by omega) r (scale_mono (Nat.le_succ n))
      (by rw [scale_succ,mul_comm]) hc' hside.2.2.1.1.1).2 (n+1) (Nat.le_succ n) le_rfl
    have hr' := hd {r.c} (by rintro _ rfl; rw [sub_self,abs_zero]; exact Real.sqrt_nonneg _)
    exact ⟨hr'.1 _ rfl,hr'.2 _ rfl⟩

end Batch
end Critical.Shield.Method.Vary


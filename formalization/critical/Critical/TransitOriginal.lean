import Critical.TransitNearby

/-! At the unrounded cutoff all bounded initial perturbations
lie inside the comparison interval of the single base experiment. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitRootInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


variable {R H : ℝ} {e : TailRange} {rates : FirstContact.Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

def FirstStart (R : ℝ) (i : Cutoff) :=
  Half.One W φ m R (q.L+1) B (scale i.last) i (q.plan i).base (i.y/i.length-1)
    (G := 1) (by intro j k; rw [sub_self,abs_zero]; norm_num)

theorem started_last
    (data : Tilt.Data W φ m q.L B J A rates e H) (hL : 2 ≤ q.L) (hj : 1 ≤ J)
    (hr : 0 < R) (hJ : Half.threshold φ q.L B R < J-1) (ha : 4*R < A)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) (u U : ℝ) :
    ∀ᶠ i in Cutoff.approach u,
      |(q.plan i).base| ≤ q.L*Real.exp (2*i.length) → q.FirstStart φ W d B s m R i →
      ∀ a : ℝ, |a| ≤ U → q.LastSegment φ W d B s m J A i ((q.plan i).base+i.width*a) := by
  have hw := (Cutoff.width_tendsto (u := u)).mul_const U
  rw [zero_mul] at hw
  filter_upwards [Seed.sqrt_defect (u := u),
    (q.model φ (Seed.copy W 0)).diverges.eventually
      (q.started_segment φ W d B s m data hL hj hr hJ ha hs),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    hw.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos s.beta)))] with i hi h h₁ h₂
  intro hb hu a ha' hcorr hx
  let p := q.terminalPoint i (q.plan i).base hcorr hb
  have hp : q.Started φ W d B s m R p i.last := by
    simpa only [Started,p,terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using hu
  obtain ⟨hl,hh⟩ := i.dyadic h₁
  have he := (h p hl hh.le (q.short_terminal hcorr hb hi) hp).2 i.last le_rfl hl
  have hd : |(q.plan i).base+i.width*a-p.c| ≤ Real.sqrt (d.s.β/2) := by
    change |(q.plan i).base+i.width*a-(q.plan i).base| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
    exact (mul_le_mul_of_nonneg_left ha' i.width_pos.le).trans h₂
  apply he (uIoo p.c ((q.plan i).base+i.width*a))
  intro x hx'
  rw [uIoo_comm] at hx'
  have hx'' := within_radius hd hx'
  exact abs_le.mpr ⟨by linarith only [hx''.1],by linarith only [hx''.2]⟩

end Critical.Trajectory.Chart

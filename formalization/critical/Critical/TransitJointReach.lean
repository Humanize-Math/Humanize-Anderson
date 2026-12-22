import Critical.TransitJointPulse
import Critical.TransitJointRapid

/-! The two-law comparison can use the uncorrected lifted mass.
The error at the upper observation scale is exactly the square of
the tolerance at the lower scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitJointReachInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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

open Trajectory.Chart MeanPath

variable {rates : Contact.Rates} {u : ℝ}

variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

variable {R U : ℝ}


open Trajectory.Body.Link

def DualReach (J κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ D > (0:ℝ), ∀ᶠ l in atTop, ∀ {w y : Record.Box},
    v.ShortClock (v.point (l+1) w) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) w) l →
    v.ShortClock (v.point (l+1) y) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) y) l →
    Ends (d.s.β/2) D (l+1) w y → FastClose κ (l+1) w y →
      ∃ x, v.JointChoice φ W d B s m J (4*(2*b.B)) l w y x

variable {κ : ℝ}

theorem dual_reach (h : Gauge.LevelTests W φ m B b.B κ)
    (hwin : Gauge.LevelWindows W φ m B b.B)
    (hσ : 8*(2*z.σ) < d.s.β/120)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (hr : 80 ≤ b.B)
    (hw : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j) :
    p.DualReach f A z J κ := by
  let v := p.installed f A z J
  obtain ⟨T,htest,hJ',hT⟩ :=
    (h.and_eventually (hwin.and (eventually_gt_atTop (J*(2*Real.pi)^2)))).exists
  obtain ⟨J',htest',M,hM⟩ := (htest.and_eventually hJ').exists
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun j => 1/Real.sqrt (scale (j+1))) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      hh.inv_tendsto_atTop.sqrt
  intro D hD
  filter_upwards [p.pair_boxes f A z hs hj hJ data,scale_tendsto.eventually hw,
    hh.eventually (gate_links W φ m B data.close),scale_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    he.eventually (ge_mem_nhds (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)),
    hM D,htest' D hD,p.level_cost f A z hs hj hJ data hσ D T,hseg]
    with l hbox hwing hlink hN hn hreg hd hcost hseg
  intro w y hc hs hc' hs' hends hfast
  let w' := v.point (l+1) w
  have hstart : LiftPoint W φ m B b.B l w' w'.c := ⟨w'.mass,hs⟩
  have hmem := Gauge.in_window (zero_le_one.trans hj) hT (w:=w) (hbox _ hc) hstart
  let g₀ := (hwing.have_gauges _ (scale_mono (Nat.le_succ l))).some
  obtain ⟨g,a,c,hpath,hend⟩ :=
    Gauge.transport_level g₀ hreg hends hmem hstart (hbox _ hc').positive
  have hy : LiftPoint W φ m B b.B l (v.point (l+1) y) (v.point (l+1) y).c :=
    ⟨(v.point (l+1) y).mass,hs'⟩
  have hint := p.pair_between f A z (y:=y) (hbox _ hc') hwing hlink hr hN hn hseg hc' hend hy
  obtain ⟨hfield,hder⟩ := hd hends hfast g hpath
  have hreset := hfield.resets (hN.trans (scale_mono (Nat.le_succ l)))
    (show v.jointRate d ≤ d.s.β/1000 from min_le_right _ _) v.hL hends hpath.initial hend.1
  obtain ⟨ha,hb⟩ := hcost hc hc' hends hpath hstart hend hder
  have hsq : Real.exp (-(8*(2*z.σ))*scale l)^2 =
      Real.exp (-(8*(2*v.massRate))*scale (l+1)) := by
    rw [scale_succ,sq,← Real.exp_add]
    change _ = Real.exp (-(8*(2*z.σ))*(scale l*2))
    congr 1
    ring
  exact ⟨c 1,hend.1,hreset,hint _ (Nat.le_succ _),hint _ le_rfl,ha.trans_eq hsq,hb.trans_eq hsq⟩

end Batch
end Critical.Shield.Method.Vary

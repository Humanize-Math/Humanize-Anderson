import Critical.TransitLevelSpeed
import Critical.TransitJointLocal

/-! Any two records with sufficiently close clock and matrix
allow the same correction, even for different original cutoffs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitJointRapidInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def RapidPairs (J κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ D > (0:ℝ), ∀ᶠ l in atTop, ∀ {w y : Record.Box},
    v.ShortClock (v.point (l+1) w) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) w) l →
    v.ShortClock (v.point (l+1) y) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) y) l →
    Ends (d.s.β/2) D (l+1) w y → FastClose κ (l+1) w y →
      v.PairAdjustment φ W d B s m J (4*(2*b.B)) l w y

variable {κ : ℝ} [StandardBorelSpace Ω] [Nonempty Ω]

theorem rapid_pairs (h : Gauge.LevelRate W φ m B b.B κ)
    (hwin : Gauge.LevelWindows W φ m B b.B)
    (hσ : 8*(2*z.σ) < d.s.β/120)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (hr : 80 ≤ b.B)
    (hw : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j) :
    p.RapidPairs f A z J κ := by
  let v := p.installed f A z J
  obtain ⟨T,htest,hJ',hT⟩ :=
    (h.and_eventually (hwin.and (eventually_gt_atTop (J*(2*Real.pi)^2)))).exists
  obtain ⟨J',htest',M,hM⟩ := (htest.and_eventually hJ').exists
  have he := level_tolerance s.beta (show 0 < 8*(2*z.σ) by have := z.decay; positivity)
  intro D hD
  filter_upwards [p.pair_boxes f A z hs hj hJ data,scale_tendsto.eventually hw,
    scale_tendsto.eventually he,hM D,htest' D hD,p.level_cost f A z hs hj hJ data hσ D T,
    p.adjustable f A z hs hj hJ hr hw data hseg] with l hbox hwing hprice hreg hd hcost hfix
  intro w y hc hs hc' hs' hends hfast
  refine hfix hc hs hc' hs' ?_
  intro _
  let w' := v.point (l+1) w
  have hstart : LiftPoint W φ m B b.B l w' w'.c := ⟨w'.mass,hs⟩
  have hmem := Gauge.in_window (zero_le_one.trans hj) hT (w:=w) (hbox _ hc) hstart
  let g₀ := (hwing.have_gauges _ (scale_mono (Nat.le_succ l))).some
  obtain ⟨g,a,c,hpath,hend⟩ :=
    Gauge.transport_level g₀ hreg hends hmem hstart (hbox _ hc').positive
  obtain ⟨ha,hb⟩ := hcost hc hc' hends hpath hstart hend (hd hends hfast g hpath)
  exact ⟨c 1,hend,ha.trans hprice.1,hb.trans hprice.2⟩

end Batch
end Critical.Shield.Method.Vary

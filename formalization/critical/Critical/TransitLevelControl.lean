import Critical.TransitLevelWindows
import Critical.TransitLevelErrors
import Critical.TransitLevelEnds
import Critical.TransitPairLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitLevelControlInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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
variable {u : ℝ}
open Trajectory.Body.Link

def LevelCost (J : ℝ) (j : ℕ) (w y : Record.Box) (a : ℝ) : Prop :=
  let v := p.installed f A z J
  let w' := v.point (j+1) w
  let y' := v.point (j+1) y
  let G := v.physicalMean φ W d B s m (v.radialChoice d B s) j
  let E := Real.exp (-(8*(2*z.σ))*scale j)
  |v.alongMean φ W d B s m (j+1) y a - v.localMean φ W d B s m (j+1) w| ≤ E^2 ∧
    |G w'.i w'.G w'.c - G y'.i y'.G a| ≤ E^2

def LevelControl (J u : ℝ) : Prop :=
  let v := p.installed f A z J
  let R := (3/2)*b.B
  ∃ᶠ T : ℝ in atTop, ∃ᶠ J' : ℝ in atTop, ∀ C > (0:ℝ),
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → v.Guard i x (l+1) → p.Present f A i x l →
      (∀ a, a = (v.plan i).base ∨ a = x →
        v.SuffixAdj i a (l+1) r.outerCost r.δ r.c ∧ v.Propagation C r.δ i a (l+1)) →
      let w := v.record i (v.plan i).base (l+1)
      let y := v.record i x (l+1)
      v.ShortClock (v.point (l+1) w) → v.Started φ W d B s m R (v.point (l+1) w) l →
      v.ShortClock (v.point (l+1) y) → v.Started φ W d B s m R (v.point (l+1) y) l →
      ¬v.Same (l+1) w y → Ends (d.s.β/2) (max C z.D) (l+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (l+1))) (a : ℝ) (c : ℝ → ℝ),
        g.LevelPath J' b.B T w y (v.point (l+1) w).c a c →
        LiftPoint W φ m B b.B l (v.point (l+1) y) (c 1) →
        p.LevelCost f A z J l w y (c 1)

variable {p f A z} {rates : Contact.Rates} {e : TailRange} {C : ℝ}

theorem LevelControl.lifts (h : p.LevelControl f A z J u)
    (ht : p.Travelled f A z J C u) (hC : 0 < C)
    (hwin : Gauge.LevelWindows W φ m B b.B)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (hw : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12)) :
    p.Lifts f A z J u := by
  let v := p.installed f A z J
  obtain ⟨T,htest,hJ',hT⟩ :=
    (h.and_eventually (hwin.and (eventually_gt_atTop (J*(2*Real.pi)^2)))).exists
  obtain ⟨J',htest',M,hM⟩ := (htest.and_eventually hJ').exists
  have he := level_tolerance s.beta (show 0 < 8*(2*z.σ) by have := z.decay; positivity)
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((p.pair_boxes f A z hs hj hJ data).and ((scale_tendsto.eventually hw).and
      ((scale_tendsto.eventually he).and (hM (max C z.D)))))
  filter_upwards [ht,ht.ends hC,htest' C hC,eventually_ge_atTop j₀] with j h₁ h₂ h₃ hj₀
  filter_upwards [h₁,h₂,h₃] with i h₁ h₂ h₃
  intro hready x l hl hl' hv hg hp w y hc hs hc' hs' hsame
  obtain ⟨hbox,hwing,hprice,hreg⟩ := h₀ l (hj₀.trans hl)
  have he := h₂ x l hl hl' hv hp hc hc'
  let w' := v.point (l+1) w
  have hstart : LiftPoint W φ m B b.B l w' w'.c := ⟨w'.mass,hs⟩
  have hmem := Gauge.in_window (zero_le_one.trans hj) hT (w:=w) (hbox _ hc) hstart
  let g₀ := (hwing.have_gauges _ (scale_mono (Nat.le_succ l))).some
  obtain ⟨g,a,c,hpath,hend⟩ :=
    Gauge.transport_level g₀ hreg he hmem hstart (hbox _ hc').positive
  obtain ⟨ha,hb⟩ := h₃ hready x l hl hl' hv hg hp (h₁ x l hl hl' hv hp) hc hs hc' hs'
    hsame he g a c hpath hend
  exact ⟨c 1,hend,ha.trans hprice.1,hb.trans hprice.2⟩

end Batch
end Critical.Shield.Method.Vary

import Critical.TransitReturnMark
import Critical.TransitEndChord
import Critical.TransitGuardRead

/-! No mass derivative is required in the escape test. The segment
bounds apply uniformly at every displacement with a surviving prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitReturnChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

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



def ReturnChords (rates : Contact.Rates) (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let T := 4*(2*b.B)
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      (p.registered f A z J).valid i x (l+1) → v.Guard i x (l+1) →
      v.Launches φ W s.half.half m.half.half i x (l+1) B (Outer.threshold φ + 1) rates →
      p.NewMark f A i x l ∧
        (p.Present f A i x l →
          v.ShortClock (v.point (l+1) (v.record i x (l+1))) →
          v.Chord φ W d B s m J T i x l ∧
          (l+1 = i.last → v.LastSegment φ W d B s m J T i x))

variable {p f A z} {u : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem ReturnChords.marks (h : p.ReturnChords f A z rates u J)
    (hB : 0 < B) (norms : Collar.normalized m) (hη : z.η < 1/512)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hf : MeasuredFamily W φ m u B J A b f)
    (hw : p.FullTop f A z J u)
    (hh : p.Reached u J A f) (ha : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    p.ReturnMarks f A z rates u J := by
  let v := p.installed f A z J
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((v.end_segments φ W d B s m hB norms hs data z.pos hη).and
      (scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))))
  filter_upwards [h,p.clock_of_guard f A z u,eventually_ge_atTop k,
    eventually_ge_atTop j₀] with j hj hclock hk hj₀
  filter_upwards [hj,hclock,hf,hw,hh,hist,b.faces (Seed.copy W 0),
    p.installed_base f A z hf,v.terminal_interval φ b (by change (0:ℝ) < 2; norm_num),
    Seed.sqrt_defect (u := u),terminal_corridor,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)]
    with i htest hc ⟨t,he,_⟩ ht hstep hhist hface hbase hterm hdef hcorr hi
  intro _ x l hl hv hprev hg hgo
  have hr := hhist.some.ready hface
  obtain ⟨hm,hu⟩ := htest hr x l hl hv hprev hg hgo
  have hkl := hk.trans hl
  have harr := hm.arrived hi hkl hv he ha (hstep hi (hkl.trans_lt hv) t he) ctrl hprev.2
  have hd := harr.domain (mem_singleton x)
  have htc := ht t he x hd (harr.first x (mem_singleton x))
  have hs' := hc x (l+1) (Nat.le_succ_of_le hl) hv hg (fun _ => htc.2.2)
  obtain ⟨hch,hend⟩ := hu (fun _ => ⟨t,he,fun _ _ => harr⟩) hs'
  obtain ⟨hseg,hN⟩ := h₀ l (hj₀.trans hl)
  exact ⟨hm,hseg.chord hN z.pos hv hcorr hdef (hbase hr) hs'
    (fun h => ⟨hterm x hd,hend h⟩) hch⟩

end Batch
end Critical.Shield.Method.Vary

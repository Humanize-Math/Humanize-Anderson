import Critical.TransitFaceBetween
import Critical.TransitGateClosed

/-! On returning at the top, both endpoints lie in the same mass
band. Every intermediate mass is safe up to the dyadic face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitFaceLastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Critical.Shooting
variable {e : TailRange} [StandardBorelSpace Ω] [Nonempty Ω]

theorem face_last (hB : 0 < B) (norms : Collar.normalized m) (hη : z.η < 1/512)
    (hd : d.s.β ≤ 10*s.δ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hwide : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hlarge : 100 < 2*b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hgate : p.GateTests f A u 1 J) :
    let v := p.installed f A z J
    ∀ᶠ i in Cutoff.approach u, ∀ x,
      v.Launches φ W s.half.half m.half.half i x i.last B (Outer.threshold φ + 1) rates →
      v.LastSegment φ W d B s m J (4*(2*b.B)) i x := by
  intro v
  have hseg := v.end_segments φ W d B s m hB norms hs data z.pos hη
  have htop := (v.model φ (Seed.copy W 0)).diverges (u := u)
  filter_upwards [history,b.faces (Seed.copy W 0),hgate,interval_width b u,
    p.face_box f A z hs data hj u,entry_valid b s.half.beta hj u,Seed.sqrt_defect (u := u),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually (gate_links W φ m B hd),
    htop.eventually hseg,htop.eventually (scale_tendsto.eventually hwindows),
    htop.eventually (scale_tendsto.eventually (eventually_ge_atTop (1:ℝ)))]
    with i hist hface ⟨hn,r₁,r₂,_,he,_⟩ hmass hbox hsafe hdef hi hk hseg' hh hN x hgo
  have hc : (p.plan f A i).base ∈ points (b.ends i) := by
    rw [← hist.some.box]
    exact (hist.some.ready hface).1.1
  obtain ⟨hx,hact⟩ := top_active hgo hwide hsafe
  let g := (hh.have_gauges _ (i.dyadic hi).1).some
  obtain ⟨F,hF,hcut,h₁,h₂⟩ := face_base hh hlarge hi g hsafe hbox hc hx hn r₂ he hsize hact
  intro hi' hx'
  have hu := p.face_between f A z hh hi hN hj g hsafe hcut hn ⟨r₂⟩ hk hbox hmass hdef
    hseg' hi' hF hc hx h₁ h₂
  have ho := uIoo_subset_uIcc (p.plan f A i).base x
  have hcc : uIcc (p.plan f A i).base x ⊆ points (b.ends i) := uIcc_subset_Icc hc hx
  exact p.face_interval f A z hh hi hj g hsafe hcut (ho.trans hcc)
    (fun t ht => hu t (ho ht)) hi' hx'

end Batch
end Critical.Shield.Method.Vary

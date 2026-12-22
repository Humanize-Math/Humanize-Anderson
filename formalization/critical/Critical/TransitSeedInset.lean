import Critical.TransitSeedFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSeedInsetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable (s : Gauge W φ m B L) (v : Gauge W φ m B M) (x : State)
  (u : Mesh q.setup M s.startTime)

def EdgeView (Z : ℝ) :=
  Seed.View.Tested (Seed.copy W 0) φ q B Z (record v.pos x) u
    s.rolling_good.2.1.1 (s.edgePaint v x u) (v.sample x).x

theorem on_edge (h : v.Viewed x Z) (hl : L ≤ M) (hu : M ≤ (⌊L⌋₊:ℝ)+1)
    (ht : 256*q.setup.loss.K*q.setup.M ≤ M)
    (he : s.EdgeSites v x u) : s.EdgeView v x u Z := by
  let p := record v.pos x
  have hh := Seed.View.cutoff u (s.border v x hl hu) h.charges.tiny
  refine ⟨h.charges,h.ready,s.border v x hl hu,h.parameters,h.principal,h.clock,
    ?_,he,hh.1,hh.2.1,hh.2.2,by linarith only [q.beta]⟩
  exact m.geometry W u (matrixCube_of_upper p.symm p.cube) s.rolling_good.2.1.1
    (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic) (v.border_width (L := L) ht hu) rfl
    (seed_commutes φ (Seed.copy W 0) B p.i p.c _)

theorem measured_edge (h : s.EdgeView v x u Z) (hl : L ≤ M)
    {f : Fourier → ℝ} (hf : Controlled Z f) :
    h.anchor.average f = snapshot P (s.fixedCourse v.pos x) Z f := by
  rw [snapshot_sync (s.edge_sync v x u) P h.charges h.tape.top hl]
  exact h.average hf

end Gauge
end Critical.Shield.Method.Vary

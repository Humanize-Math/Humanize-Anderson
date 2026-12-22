import Critical.TransitSeedMeasure
import Critical.TransitResetWalk
import Critical.SamplingEntry
import Critical.PathFixedPrefix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSeedSitesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (s : Gauge W φ m B L)

def fragment (x : State) : Paint (Space Ω) :=
  let p := record s.pos x
  let b := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  (m.rule W (s.mesh x) (Readout.reference p) ⌊p.i.length⌋₊).paint (s.mesh x)
    (s.start x).good.2.1.1 b

def Viewed (x : State) (Z : ℝ) :=
  Seed.View.Tested (Seed.copy W 0) φ q B Z (record s.pos x) (s.mesh x)
    (s.start x).good.2.1.1 (s.fragment x) (s.sample x).x

structure Supplied : Prop where
  ready : ∀ x, Seed.Ready φ (Seed.copy W 0) q 2 B L (record s.pos x).i
  parameters : ∀ x, Record.Parameters φ (Seed.copy W 0) (record s.pos x) (2*β)
    (Critical.Budget.tau Critical.Budget.a)
  averages : ∀ x, let p := record s.pos x
    Principal p.kinetic → m.EarlierAverages W φ (2+1) B L p.i p.c
      (matrixCube_of_upper p.symm p.cube)

theorem obtain_view (h : s.Supplied) (hc : Seed.View.Charges q L Z)
    (hw : s.Works J R) (hx : CheckAt s x J R (-β*M) i) (hl : M ≤ 2*L) :
    s.Viewed x Z := by
  let p := record s.pos x
  have hp := Trajectory.Body.principal s.pos x hx.valid s.large
  have hG := matrixCube_of_upper p.symm p.cube
  have hb : |(s.sample x).x| ≤ 2*β/1000 := by
    change |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ _
    rw [show p = record s.pos x from rfl,clock_eq _ _ hx.valid.toInside,
      (values s.pos _ hx.valid.toInside).2.2,record_length]
    exact hx.valid.clock
  have hs := s.start x
  have hh := Seed.View.cutoff (s.mesh x) (Opening.current hs) hc.tiny
  refine ⟨hc,h.ready x,Opening.current hs,h.parameters x,hp,hb,?_,?_,hh.1,hh.2.1,hh.2.2,?_⟩
  · exact m.geometry W (s.mesh x) hG hs.good.2.1.1
      (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic) (s.fits_at x) rfl
        (seed_commutes φ (Seed.copy W 0) B p.i p.c _)
  · intro j hj
    have hu : Seed.View.cut (s.mesh x) ≤ i := by
      apply Mesh.first_le
      have he : -(2*β)*L ≤ -β*M := by nlinarith only [q.beta,hl]
      exact he.trans hx.face.inside.2
    obtain ⟨A,hA⟩ := hw.inward x hx.valid
    have he := hA.reliable.2 i hx.face.bound (hx.cap.near hw.pos hA.gap hx.face).1
    have hj' := hj.trans_le hh.1
    let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
    refine ⟨?_,h.averages x hp _ (s.mesh x) j hj'⟩
    intro u
    exact (measureReal_mono (m.alarms W (s.mesh x) (Readout.reference p)
      hs.good.2.1.1 d j u)).trans ((he _ (hj.trans_le hu)).safe u)
  · linarith only [q.beta]

end Gauge

end Critical.Shield.Method.Vary

import Critical.TransitJointField
import Critical.TransitFreezeSites
import Critical.TransitSeedAvailable

/-! On a lifted path the interior test itself supplies reliability
through the last mesh point. No additional site argument is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelViewedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem interior_view (h : s.Supplied) (hc : Seed.View.Charges q L Z)
    (hx : Trajectory.Body.Safe β J L x) (hi : Interior (s.sample x) P R u) :
    s.Viewed x Z := by
  let p := record s.pos x
  have hp := Trajectory.Body.principal s.pos x hx s.large
  have hG := matrixCube_of_upper p.symm p.cube
  have hb : |(s.sample x).x| ≤ 2*β/1000 := by
    change |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ _
    rw [show p = record s.pos x from rfl,clock_eq _ _ hx.toInside,
      (values s.pos _ hx.toInside).2.2,record_length]
    exact hx.clock
  have hs := s.start x
  have hh := Seed.View.cutoff (s.mesh x) (Opening.current hs) hc.tiny
  refine ⟨hc,h.ready x,Opening.current hs,h.parameters x,hp,hb,?_,?_,hh.1,hh.2.1,hh.2.2,?_⟩
  · exact m.geometry W (s.mesh x) hG hs.good.2.1.1
      (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic) (s.fits_at x) rfl
        (seed_commutes φ (Seed.copy W 0) B p.i p.c _)
  · intro j hj
    have hj' := hj.trans_le hh.1
    let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
    refine ⟨?_,h.averages x hp _ (s.mesh x) j hj'⟩
    intro u
    exact (measureReal_mono (m.alarms W (s.mesh x) (Readout.reference p)
      hs.good.2.1.1 d j u)).trans ((hi.trusted _ hj').safe u)
  · linarith only [q.beta]


theorem interior_pinned {ε : ℝ} (h : s.Supplied) (hc : Seed.View.Charges q L L)
    (hx : Trajectory.Body.Safe β J L x) (hi : Interior (s.sample x) P R u)
    (hε : Freeze.Tolerance (10*q.δ) ε) (hh : 1/Real.sqrt L ≤ ε)
    (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    ∃ a : RealAxis.Anchor φ (Seed.copy W 0), a.law = stateLaw W φ L x ∧
      a.sized L (Seed.View.D q) α ∧ ∀ f, Controlled L f →
        a.average f = s.still L f (-L,x,0) := by
  have hr : matrixCube (record s.pos x).G ε := by
    rw [(values s.pos _ hx.toInside).2.2]
    exact Trajectory.Body.cube _ (hx.small.trans hh)
  simp only [stateLaw,Gauge.still,neg_neg,dif_pos s.pos]
  exact s.pinned_measure s x (s.interior_view h hc hx hi) le_rfl rfl hε hr le_rfl ha

end Gauge
end Critical.Shield.Method.Vary

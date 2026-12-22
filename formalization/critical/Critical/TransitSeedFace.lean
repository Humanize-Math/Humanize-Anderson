import Critical.TransitSeedMotion
import Critical.StripOld

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSeedFaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- At the integral face of the strip, the longer physical record still
uses the integer and microscopic time of the shorter end. -/
theorem border (hl : L ≤ M) (hu : M ≤ (⌊L⌋₊:ℝ)+1) :
    Opening φ (Seed.copy W 0) q (2+1) B M (record v.pos x).i ⌊L⌋₊ s.startTime := by
  refine ⟨v.start x,?_,?_,⟨(v.start x).good.1,s.rolling_good.2⟩,?_⟩
  · rw [record_length]
    exact Nat.floor_mono hl
  · rwa [record_length]
  rw [startTime,micro,record_length]

theorem border_grid (hb : 2*β ≤ 1) (hl : L ≤ M) (hu : M ≤ (⌊L⌋₊:ℝ)+1) :
    Nonempty (Mesh q.setup M s.startTime) :=
  s.old_exists 0 hb hl (by linarith only [s.large,hu,Nat.floor_le s.pos.le])

include v in
theorem border_width (h : 256*q.setup.loss.K*q.setup.M ≤ M)
    (hu : M ≤ (⌊L⌋₊:ℝ)+1) : Fits q.setup M ⌊L⌋₊ m.width.B := by
  refine ⟨v.width.room,?_⟩
  have hn : M/2 ≤ (⌊L⌋₊:ℝ) := by linarith only [v.large,hu]
  have hh := half_pos v.pos
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (hh.trans_le hn)),one_mul]
  refine le_trans ?_ (pow_le_pow_left₀ hh.le hn 2)
  linarith only [mul_le_mul_of_nonneg_right h v.pos.le]

variable (u : Mesh q.setup M s.startTime)

def edgePaint : Paint (Space Ω) :=
  let p := record v.pos x
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  (m.rule W u (Readout.reference p) ⌊L⌋₊).paint u s.rolling_good.2.1.1 d

def edgeCourse : Course (Space Ω) m :=
  let p := record v.pos x
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let a := Readout.reference p
  let f := m.rule W u a ⌊L⌋₊
  ⟨p.i,(v.sample x).x,M,_,u,a,
    fun j => (((f.flow u s.rolling_good.2.1.1 d).layer d j).start)⟩

theorem edge_sync : Sync (s.fixedCourse v.pos x) (s.edgeCourse v x u) := by
  let p := record v.pos x
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  exact ⟨rfl,rfl,rfl,fun _ ht => Sync.phases s.rolling_good.2.1.1
    (Readout.reference p) d W m (r := s.grid) (p := u) ht⟩

def EdgeSites : Prop :=
  let p := record v.pos x
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let f := s.edgePaint v x u
  ∀ j < Seed.View.cut u, Seed.Earlier (law P : Measure (Space Ω)) q p.i
    (v.sample x).x u j ((f.flow u s.rolling_good.2.1.1).layer d j) ((f.masks u).cell j)

end Gauge
end Critical.Shield.Method.Vary

import Critical.TransitSeedLaws
import Critical.TransitFreezeGeometry
import Critical.TransitFreezeBand
import Critical.SpatialTop

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeSitesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Terminal sensing at fixed identity reference with physical phases untouched. -/
def pinned (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (Z : ℝ) (f : Fourier → ℝ) : ℝ :=
  ∫ ω, f (realPart (kernel16 (Seed.View.observed
    ((a.pre (a.r.firstFace (-Critical.Budget.a*Z))).A ω) Screen.iso Z)))
    ∂(law P : Measure (Space Ω))

theorem pinned_sync {b : Course (Space Ω) m}
    (h : Sync a b) (P : ProbabilityMeasure Ω)
    (hc : Seed.View.Charges q b.N Z) (ht : b.τ ≤ Real.exp (-b.N)^2) (ha : a.N ≤ b.N)
    (f : Fourier → ℝ) :
    pinned P a Z f = pinned P b Z f := by
  have hx : b.r.logPoint 0 ≤ -b.N := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    have he := Real.log_le_log (Real.sqrt_pos.mpr (b.r.pos 0))
      (Real.sqrt_le_sqrt (b.r.start.trans_le ht))
    rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
  obtain ⟨hl,hu,hv⟩ := Seed.View.interval hc
  obtain ⟨he,hp⟩ := b.r.first_match a.r h.start.symm (hx.trans hl)
    ((hu.trans hv).trans_eq (final_radius b).symm)
    ((hu.trans hv).trans ((mul_le_mul_of_nonpos_left ha
      (neg_nonpos.mpr q.beta.le)).trans_eq (final_radius a).symm))
  rw [pinned,pinned,← he,h.phase _ (fun l h => (hp l h).symm)]

namespace Gauge
variable (s : Gauge W φ m B L)

open Classical in
def still (Z : ℝ) (f : Fourier → ℝ) (w : Input) : ℝ :=
  if h : 0 < -w.1 then pinned P (s.fixedCourse h w.2.1) Z f else 0


variable {ε : ℝ} (v : Gauge W φ m B M) (x : State)

theorem pinned_measure (h : v.Viewed x Z) (hl : L ≤ M)
    (he : ⌊M⌋₊ = ⌊L⌋₊) (hε : Freeze.Tolerance (10*q.δ) ε)
    (hr : matrixCube (record v.pos x).G ε)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    ∃ a : RealAxis.Anchor φ (Seed.copy W 0), a.law = (record v.pos x).law φ (Seed.copy W 0) ∧
      a.sized Z C α ∧ ∀ f, Controlled Z f →
      a.average f = pinned P (s.fixedCourse v.pos x) Z f := by
  let p := record v.pos x
  have hg := m.shifted_geometry W (v.mesh x) (matrixCube_of_upper p.symm p.cube)
    (v.start x).good.2.1.1 (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic)
    hε Spatial.identityCube hr (v.fits_at x) rfl (seed_commutes φ (Seed.copy W 0) B p.i p.c _)
  refine ⟨h.frozen Spatial.identityCube hg, rfl, h.frozen_size _ hg hc ha, ?_⟩
  intro f hf
  rw [s.fixed_rolling hl,pinned_sync (s.rolling_sync v x hl he) P h.charges h.tape.top hl,
    pinned,Spatial.iso_eq]
  exact h.frozen_average _ hg hf

theorem pinned_edge (u : Mesh q.setup M s.startTime) (h : s.EdgeView v x u Z)
    (hl : L ≤ M) (hu : M ≤ (⌊L⌋₊:ℝ)+1) (ht : 256*q.setup.loss.K*q.setup.M ≤ M)
    (hε : Freeze.Tolerance (10*q.δ) ε) (hr : matrixCube (record v.pos x).G ε)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    ∃ a : RealAxis.Anchor φ (Seed.copy W 0), a.law = (record v.pos x).law φ (Seed.copy W 0) ∧
      a.sized Z C α ∧ ∀ f, Controlled Z f →
      a.average f = pinned P (s.fixedCourse v.pos x) Z f := by
  let p := record v.pos x
  have hg := m.shifted_geometry W u (matrixCube_of_upper p.symm p.cube)
    s.rolling_good.2.1.1 (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic)
    hε Spatial.identityCube hr (v.border_width (L := L) ht hu) rfl
    (seed_commutes φ (Seed.copy W 0) B p.i p.c _)
  refine ⟨h.frozen Spatial.identityCube hg, rfl, h.frozen_size _ hg hc ha, ?_⟩
  intro f hf
  rw [pinned_sync (s.edge_sync v x u) P h.charges h.tape.top hl,pinned,Spatial.iso_eq]
  exact h.frozen_average _ hg hf

end Gauge
end Critical.Shield.Method.Vary

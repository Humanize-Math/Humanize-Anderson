import Critical.TransitLevelViewed
import Critical.TransitMidBand
import Critical.TransitMidSetup
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidPinnedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem pinned_mid_sync {b : Course (Space Ω) m}
    (h : Sync a b) (P : ProbabilityMeasure Ω)
    (hc : Seed.View.Middle q b.N Z) (ht : b.τ ≤ Real.exp (-b.N)^2) (ha : a.N ≤ b.N)
    (f : Fourier → ℝ) :
    pinned P a Z f = pinned P b Z f := by
  have hx : b.r.logPoint 0 ≤ -b.N := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    have he := Real.log_le_log (Real.sqrt_pos.mpr (b.r.pos 0))
      (Real.sqrt_le_sqrt (b.r.start.trans_le ht))
    rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
  obtain ⟨hl,hu,hv⟩ := hc.interval
  obtain ⟨he,hp⟩ := b.r.first_match a.r h.start.symm (hx.trans hl)
    ((hu.trans hv).trans_eq (final_radius b).symm)
    ((hu.trans hv).trans ((mul_le_mul_of_nonpos_left ha
      (neg_nonpos.mpr q.beta.le)).trans_eq (final_radius a).symm))
  rw [pinned,pinned,← he,h.phase _ (fun l h => (hp l h).symm)]

namespace Gauge
variable (s : Gauge W φ m B L)


theorem mid_measure (x : State) {ε : ℝ} (h : s.Viewed x L) (hm : Seed.View.Middle q L Z)
    (hε : Freeze.Tolerance (10*q.δ) ε) (hr : matrixCube (record s.pos x).G ε) :
    ∃ a : RealAxis.Anchor φ (Seed.copy W 0), a.law = (record s.pos x).law φ (Seed.copy W 0) ∧
      a.sized L (Seed.View.D q) (2*β/1000) ∧ ∀ f, Controlled L f →
      a.average f = pinned P (s.fixedCourse s.pos x) Z f := by
  let p := record s.pos x
  have hg := m.shifted_geometry W (s.mesh x) (matrixCube_of_upper p.symm p.cube)
    (s.start x).good.2.1.1 (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic)
    hε Spatial.identityCube hr (s.fits_at x) rfl (seed_commutes φ (Seed.copy W 0) B p.i p.c _)
  refine ⟨h.mid_anchor hm Spatial.identityCube hg,rfl,h.mid_size hm _ hg,?_⟩
  intro f hf
  rw [s.fixed_rolling le_rfl,pinned_mid_sync (s.rolling_sync s x le_rfl rfl) P hm h.tape.top le_rfl,
    pinned,Spatial.iso_eq]
  exact h.mid_average hm _ hg hf

theorem interior_mid {ε X : ℝ} (h : s.Supplied) (hc : s.MidSetup X Z)
    (hx : Trajectory.Body.Safe β J L x) (hi : Interior (s.sample x) P R u)
    (hε : Freeze.Tolerance (10*q.δ) ε) (hh : 1/Real.sqrt L ≤ ε) :
    ∃ a : RealAxis.Anchor φ (Seed.copy W 0), a.law = stateLaw W φ L x ∧
      a.sized L (Seed.View.D q) (2*β/1000) ∧ ∀ f, Controlled L f →
        a.average f = s.still Z f (-L,x,0) := by
  have hr : matrixCube (record s.pos x).G ε := by
    rw [(values s.pos _ hx.toInside).2.2]
    exact Trajectory.Body.cube _ (hx.small.trans hh)
  simp only [stateLaw,Gauge.still,neg_neg,dif_pos s.pos]
  exact s.mid_measure x (s.interior_view h hc.charges hx hi) hc.middle hε hr

end Gauge
end Critical.Shield.Method.Vary

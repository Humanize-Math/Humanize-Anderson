import Critical.TransitFreezeLaws

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndAnchorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- A longer slot endpoint contains all modes and Lipschitz budgets requested
at the target length. -/
theorem end_controlled {f : Fourier → ℝ} (hf : Controlled Z f) (h : Z ≤ A) : Controlled A f := by
  refine ⟨hf.toSmoothCylinder,fun x y he => hf.cutoff x y ?_,fun x y =>
    (hf.gradient x y).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) dist_nonneg)⟩
  intro k hk
  apply he
  simp only [RealAxis.testModes,Finset.mem_product,Column.mem_modes] at hk ⊢
  exact ⟨hk.1.trans (Real.exp_le_exp.mpr (by linarith only [h])),
    hk.2.trans (Real.exp_le_exp.mpr (by linarith only [h]))⟩

namespace Gauge

open Critical.Budget

/-- At the target length Z the source slot is at most four times as long.
The actual stronger damping exponent still lies in the permitted interval. -/
theorem end_sized {a : RealAxis.Anchor φ (Seed.copy W 0)}
    (hs : a.sized A C α) (he : a.ξ*a.N = tau Critical.Budget.a * A)
    (hZ : Z ≤ A) (hA : A ≤ 4*Z) (h₀ : 0 ≤ Z) : a.sized Z C α := by
  refine ⟨hs.1,?_,?_⟩
  · rcases le_total 0 α with h|h
    · exact (mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 10*α)).trans hs.2.1
    rw [he]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h] : 10*α ≤ 0) h₀).trans
      (mul_nonneg (by norm_num [tau,Critical.Budget.a]) (h₀.trans hZ))
  rw [he]
  unfold tau Critical.Budget.a
  linarith only [h₀,hA]

variable (s : Gauge W φ m B A) (v : Gauge W φ m B M) (x : State)
    {ε : ℝ} (hZ : Z ≤ A) (hA : A ≤ 4*Z) (h₀ : 0 ≤ Z)
include hZ hA h₀ in
theorem terminal_measure (h : v.Viewed x A) (hl : A ≤ M)
    (he : ⌊M⌋₊ = ⌊A⌋₊) (hε : Freeze.Tolerance (10*q.δ) ε)
    (hr : matrixCube (record v.pos x).G ε)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    ∃ a : RealAxis.Anchor φ (Seed.copy W 0), a.law = (record v.pos x).law φ (Seed.copy W 0) ∧
      a.sized Z C α ∧ ∀ f, Controlled Z f →
      a.average f = pinned P (s.fixedCourse v.pos x) A f := by
  let p := record v.pos x
  have hg := m.shifted_geometry W (v.mesh x) (matrixCube_of_upper p.symm p.cube)
    (v.start x).good.2.1.1 (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic)
    hε Spatial.identityCube hr (v.fits_at x) rfl (seed_commutes φ (Seed.copy W 0) B p.i p.c _)
  refine ⟨h.frozen Spatial.identityCube hg, rfl, end_sized (h.frozen_size _ hg hc ha)
    (Seed.View.rate_eq h.charges.positive) hZ hA h₀, ?_⟩
  intro f hf
  rw [s.fixed_rolling hl,pinned_sync (s.rolling_sync v x hl he) P h.charges h.tape.top hl,
    pinned,Spatial.iso_eq]
  exact h.frozen_average _ hg (end_controlled hf hZ)

include hZ hA h₀ in
theorem terminal_edge (u : Mesh q.setup M s.startTime) (h : s.EdgeView v x u A)
    (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1) (ht : 256*q.setup.loss.K*q.setup.M ≤ M)
    (hε : Freeze.Tolerance (10*q.δ) ε) (hr : matrixCube (record v.pos x).G ε)
    (hc : Seed.View.D q ≤ C) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    ∃ a : RealAxis.Anchor φ (Seed.copy W 0), a.law = (record v.pos x).law φ (Seed.copy W 0) ∧
      a.sized Z C α ∧ ∀ f, Controlled Z f →
      a.average f = pinned P (s.fixedCourse v.pos x) A f := by
  let p := record v.pos x
  have hg := m.shifted_geometry W u (matrixCube_of_upper p.symm p.cube)
    s.rolling_good.2.1.1 (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic)
    hε Spatial.identityCube hr (v.border_width (L := A) ht hu) rfl
    (seed_commutes φ (Seed.copy W 0) B p.i p.c _)
  refine ⟨h.frozen Spatial.identityCube hg, rfl, end_sized (h.frozen_size _ hg hc ha)
    (Seed.View.rate_eq h.charges.positive) hZ hA h₀, ?_⟩
  intro f hf
  rw [pinned_sync (s.edge_sync v x u) P h.charges h.tape.top hl,pinned,Spatial.iso_eq]
  exact h.frozen_average _ hg (end_controlled hf hZ)

end Gauge
end Critical.Shield.Method.Vary

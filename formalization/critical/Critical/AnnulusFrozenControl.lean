import Critical.AnnulusFrozenObserved
import Critical.AnnulusFrozenNative
import Critical.TransitHeatFarActivation
import Critical.TransitLockedContact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenControlInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {κ H Q y R : ℝ} {k : ℕ}


/-- The physical decision course is tested only up to the face in
question. The same exceptional-events test pays for both the total
number of occupied scales and conditioning on raw noise in a ball. -/
def LockedControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R κ H : ℝ) : Prop :=
  ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ},
    s.Room w → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
    -A/100 ≤ y → y < -β*A → Through (s.lockedSample w.2.1) P y R →
    LockedTests W φ (s.lockedSample w.2.1) (s.grid.firstFace y) κ H

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem LockedControl.native (h : LockedControl W φ m B J R κ H)
    (hκ : 0 < κ) (prof : m.Profiles) (hb : 0 < B) (hQ : 0 ≤ Q)
    (hh : Q+10 ≤ H) {D : ℝ} (hd : 0 ≤ D) (he : D ≤ H) :
    ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, FrozenNative W φ m B J R n f κ D Q := by
  obtain ⟨n,hn,hs⟩ := m.locked_past W φ prof (by norm_num : (0:ℝ) ≤ 2+1)
    hb hQ (half_pos hκ)
  refine ⟨n,hn,fun f => ?_⟩
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [h,hs f,eventually_ge_atTop (20*V/β)] with A h₁ h₂ h₃ s w y g hw hx hy hy' hu
  have ht := h₁ g hw hx hy hy' hu
  have hv : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp h₃
  have hbound : s.grid.firstFace y ≤ s.grid.k := by
    refine s.grid.first_le ?_
    have hp : y ≤ s.grid.logPoint s.grid.k := by
      exact hy'.le.trans_eq (final_radius (s.lockedFixed s.pos w.2.1)).symm
    exact hp.trans (s.grid.logPoint_mono (Nat.le_succ _))
  refine ⟨g.frozen_active hw hx hv ht hbound,g.frozen_cells hw hx hκ he hd ht hbound,?_⟩
  intro k hk
  let p := record s.pos w.2.1
  let hG := matrixCube_of_upper p.symm p.cube
  let Z := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let r := s.mesh w.2.1
  let hr := (s.start w.2.1).good.2.1.1
  have hk' : s.grid.firstFace y ≤ (s.lockedSample w.2.1).r.k :=
    hbound.trans_eq (s.mesh_eq w.2.1).1.symm
  have he' := h₂ (c := p.c) (x := Z) hG hr r (s.start w.2.1)
    (point_mass p.size.length p.mass) (principal s.pos w.2.1 hx s.large)
    (s.locked_regular_sample hx) (fun j hj => ht.trusted j (hj.trans hk))
    (ht.price hκ hk.le hk' hh)
  exact frozen_past_law (n := (⌊p.i.length⌋₊:ℝ)) s hr
    (congrArg (fun u : ℝ => (⌊u⌋₊:ℝ)) (record_length s.pos w.2.1))
    g hw r (s.mesh_eq w.2.1).2 (s.mesh_eq w.2.1).1 k n f (Real.exp (-Q*A)) he'

end Gauge
end Critical.Shield.Method.Vary

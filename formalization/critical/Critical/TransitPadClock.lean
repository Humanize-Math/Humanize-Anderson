import Critical.TransitMomentFlight
import Critical.AnnulusPointMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadClockFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)

private theorem prior {b : ℝ} {a : Plan b} {τ : ℝ}
    (r : Mesh q.setup A τ) (p : Mesh a.setup A τ)
    (hA : 0 ≤ A) (hb : b ≤ β) (hg : q.setup.g = a.setup.g)
    {i : ℕ} (hi : i < r.k) : i ≤ p.k ∧ r.t i = p.t i := by
  have stop : r.t r.k ≤ p.t p.k := by
    rw [r.stop,p.stop,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hb hA]
  induction i with
  | zero => exact ⟨Nat.zero_le _,r.start.trans p.start.symm⟩
  | succ i ih =>
    obtain ⟨hi',he⟩ := ih (Nat.lt_of_succ_lt hi)
    have hu := (r.increasing hi.le le_rfl).trans stop
    have ht : r.t i < r.t (i+1) := by
      rw [← r.full i hi]
      exact lt_mul_of_one_lt_left (r.pos _) (lt_add_of_pos_right _ q.ratio)
    have hj : i < p.k := lt_of_le_of_ne hi' fun hx => by
      have hh : i = p.k := hx
      have he := he.trans (congrArg p.t hh)
      exact not_le_of_gt ht (hu.trans he.ge)
    refine ⟨hj,le_antisymm ?_ ?_⟩
    · rcases Nat.eq_or_lt_of_le hj with hj|hj
      · rw [show i+1 = p.k from hj] at hu ⊢; exact hu
      rw [← p.full i hj,← r.full i hi,he,hg]
    · have h := (p.step i hj).2
      rw [← r.full i hi,he,hg]
      exact h

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}

/-- The equality on the initial portion includes every old layer,
up to the left endpoint of the final partial layer. -/
structure PadPrefix (s : Gauge W φ m B A) (t : Gauge W φ r B A) : Prop where
  same : m.d.φ = r.d.φ
  common : ∀ i < s.grid.k, i ≤ t.grid.k ∧ s.grid.t i = t.grid.t i

theorem pad_prefix (s : Gauge W φ m B A) (t : Gauge W φ r B A)
    (hb : b ≤ β) (hg : q.g = a.g) (he : m.d.φ = r.d.φ) : s.PadPrefix t :=
  ⟨he, fun _ hi => prior s.grid t.grid s.pos.le hb hg hi⟩

theorem PadPrefix.face (h : s.PadPrefix t) {x : ℝ} (p : s.Shot x) (q : t.Shot y)
    (hl : x ≤ y) : s.grid.firstFace x ≤ t.grid.firstFace y := by
  by_contra! hh
  have he := p.inside (j:=s.grid.firstFace x-1) (by omega)
  have ht := Nat.lt_of_le_of_lt (show t.grid.firstFace y+1 ≤ s.grid.firstFace x from hh)
    (show s.grid.firstFace x < s.grid.k from by omega)
  obtain ⟨hu,hv⟩ := h.common _ ht
  have hw : x ≤ s.grid.logPoint (t.grid.firstFace y+1) := by
    have hg := hl.trans q.arc.2
    simpa only [Mesh.logPoint,min_eq_left hu,min_eq_left ht.le,hv] using hg
  exact not_le_of_gt hh (s.grid.first_le hw)

theorem PadPrefix.aligned (h : s.PadPrefix t) {x : ℝ} (p : s.Shot x)
    {i : ℕ} (hi : i ≤ s.grid.firstFace x) : s.grid.t i = t.grid.t i := by
  rcases Nat.eq_zero_or_pos (s.grid.firstFace x) with he|he
  · rw [show i = 0 by omega,s.grid.start,t.grid.start]
  have hu := p.inside (j:=s.grid.firstFace x-1) (by omega)
  exact (h.common i (by omega)).2

end Gauge
end Critical.Shield.Method.Vary

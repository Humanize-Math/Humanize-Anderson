import Critical.RollingOrder
import Critical.ResetIncoming

/-! A bounded comparison and a one-insertion estimate imply both
forms of admissibility on the new schedule. For a strict incoming
state we recover the margin, and for a weak state the prefix needed
for the unscaled mean estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 155000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {x : State} {j : ℕ} {S : ℝ} {g : Gauge W φ m B A} {v : Gauge W φ m B M}
open Reset (PrefixCap IncomingFacts)

theorem switch_test (h : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -β*M) (hs : S ≤ R) (hv : Through (v.sample x) P y S)
    (ht : t ≤ y) (hf : Face (g.rolling M x) t j)
    (hp : PrefixCap (g.rolling M x) P j t R ∨ (j = 0 ∧ t = g.grid.logPoint 0)) :
    |heightAt (g.rolling M x) P j t| ≤ (5*S+1)*(g.rolling M x).i.variance := by
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  obtain ⟨i,hi⟩ := g.earlier_face (x := x) v hl hf.inside (ht.trans hy)
  have hc : Through (v.sample x) P t R := fun k hk z hz h' =>
    (hv k hk z hz (h'.trans ht)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hs]) (v.sample x).i.variance_pos.le)
  have hh := h.compare hn he g v x hx (ht.trans hy) hf hi hc hp
  have hh' := (abs_sub_abs_le_abs_sub _ _).trans hh
  rw [g.same_input (x := x) v hl]
  linarith only [hh',hv i hi.bound t hi.inside ht]

theorem switch_grid (h : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -β*M) (hs : S ≤ R) (hv : Through (v.sample x) P y S) :
    ComparedGrid (g.rolling M x) P y R (5*S) := by
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  refine ⟨fun _ hj => g.radial_cont hx hl he.le hj,?_,?_,?_⟩
  · intro ht
    exact switch_test h hn he hx hy hs hv ht
      ⟨Nat.zero_le _,g.grid.arc_left 0⟩ (.inr ⟨rfl,rfl⟩)
  · intro i hi ht hp
    exact h.jump hn he g x hx _ hi (ht.trans hy) hp
  intro i hi u hu ht hp
  exact switch_test h hn he hx hy hs hv ht ⟨hi,hu⟩ (.inl hp)

theorem switch_margin (h : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -β*M) (hr : 40 ≤ R) (hv : Margin (v.sample x) P y R) :
    Through (g.rolling M x) P y (19/20*R) := by
  have hh := switch_grid (g := g) h hn he hx hy (by linarith only [hr] : 9/10*R ≤ R)
    (Gauge.margin_through.mp hv)
  exact (hh.extend (S := R) (by linarith) (by linarith) (by linarith)).through (by linarith)

theorem switch_prefix (h : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -β*M) (hr : 40 ≤ R) (hv : Through (v.sample x) P y R)
    (hj : j ≤ g.grid.k) : PrefixCap (g.rolling M x) P j y R := by
  have hh := switch_grid (g := g) h hn he hx hy le_rfl hv
  have h' := (hh.extend (S := 11/10*R) (by linarith) (by linarith) (by linarith)).through
    (by linarith)
  intro i hi t ht hu
  exact (h' i (hi.trans hj) t ht hu).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) (g.rolling M x).i.variance_pos.le)

end Critical.Shield.Method.Vary

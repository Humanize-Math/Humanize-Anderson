import Critical.TransitPadClock
import Critical.AlarmHalfState

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseAlignFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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
variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}

/-- Agreement up to the open last interval. Only potential values and the
trigger test are used, so no gauge at intermediate parameters is needed. -/
structure Prefix (s : Gauge W φ m B A) (t : Gauge W φ r B A) : Prop
    extends s.PadPrefix t where
  prior : ∀ i < s.grid.k, i < t.grid.k
  included : ∀ i < s.grid.k, s.grid.arc i ⊆ t.grid.arc i
  pre : ∀ i < s.grid.k, ∀ {M : ℝ} (hM : 0 < M) (x : State),
    (s.fixedCourse hM x).pre i = (t.fixedCourse hM x).pre i
  risk : ∀ (T : Modes.Sample (Space Ω)) (u : ℝ) (z : Space Ω) (y : UnitTorus),
    (Screen.rayleigh (Frozen.fixed (mul_pos (by norm_num) q.setup.pos) q.setup.small) (Screen.form (T.A z)) u (testing (m.width.B*Real.sqrt u) y) <
        6*(10*q.setup.δ) ∧ (m.probes (Real.sqrt u)).run T (Frozen.fixed (mul_pos (by norm_num) q.setup.pos) q.setup.small) u
          (m.C*(⌊A⌋₊:ℝ)*Real.sqrt u) z y < 2*m.H) ↔
    (Screen.rayleigh (Frozen.fixed (mul_pos (by norm_num) a.setup.pos) a.setup.small) (Screen.form (T.A z)) u (testing (r.width.B*Real.sqrt u) y) <
        6*(10*a.setup.δ) ∧ (r.probes (Real.sqrt u)).run T (Frozen.fixed (mul_pos (by norm_num) a.setup.pos) a.setup.small) u
          (r.C*(⌊A⌋₊:ℝ)*Real.sqrt u) z y < 2*r.H)

theorem Prefix.refl (s : Gauge W φ m B A) : Prefix s s :=
  ⟨pad_prefix s s le_rfl rfl rfl,fun _ => id,fun _ _ => Set.Subset.rfl,
    fun _ _ _ _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩

theorem Prefix.trans {b' : ℝ} {a' : Plan b'} {r' : Method a'.setup}
    {u : Gauge W φ r' B A} (h : Prefix s t) (h' : Prefix t u) : Prefix s u where
  same := h.same.trans h'.same
  common i hi := ⟨(h'.common i (h.prior i hi)).1,
    (h.common i hi).2.trans (h'.common i (h.prior i hi)).2⟩
  prior i hi := h'.prior i (h.prior i hi)
  included i hi := (h.included i hi).trans (h'.included i (h.prior i hi))
  pre i hi _ hM x := (h.pre i hi hM x).trans (h'.pre i (h.prior i hi) hM x)
  risk T v z y := (h.risk T v z y).trans (h'.risk T v z y)

theorem Prefix.half (s : Gauge W φ m B A) (t : Gauge W φ m.half B A) :
    Prefix s t := by
  have he := pad_prefix s t (by linarith only [q.beta]) rfl rfl
  have hA : A ≤ 2*A := by linarith only [s.pos]
  refine ⟨he,?_,fun i hi => Half.included s.grid t.grid hA hi,?_,fun _ _ _ _ => Iff.rfl⟩
  · intro i hi
    obtain ⟨hu,hv⟩ := he.common i hi
    refine lt_of_le_of_ne hu ?_
    intro e
    have hc := s.grid.last i hi.le
    rw [hv,e,t.grid.stop,Real.exp_le_exp] at hc
    linarith only [hc,mul_pos q.beta s.pos]
  · intro i hi M hM x
    let p := record hM x
    let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
    let c := Readout.reference p
    let hn := s.rolling_good.2.1.1
    change ((m.rule W s.grid c ⌊A⌋₊).flow s.grid hn d).before d i =
      ((m.half.rule W t.grid c ⌊A⌋₊).flow t.grid hn d).before d i
    rw [Rule.before,Rule.before]
    exact Half.state (r := s.grid) (s := t.grid) m W c hn d hA hi

theorem Shot.early {x : ℝ} (p : s.Shot x) (hx : x < -β*A) :
    s.grid.firstFace x < s.grid.k := by
  refine lt_of_le_of_ne p.bound ?_
  intro e
  have hc : s.grid.t (s.grid.firstFace x) ≤ RealAxis.HeatSymbol.time (-x) :=
    (s.grid.onArc p.bound p.arc).before
  rw [e,s.grid.stop,RealAxis.HeatSymbol.time,neg_neg,sq,← Real.exp_add,Real.exp_le_exp] at hc
  linarith only [hx,hc]

theorem Prefix.shot {x : ℝ} (h : Prefix s t) (p : s.Shot x) (hx : x < -β*A) :
    t.Shot x ∧ s.grid.firstFace x = t.grid.firstFace x := by
  have hi := p.early hx
  have hu := h.included _ hi p.arc
  obtain ⟨hl,hr⟩ := t.grid.first_spec ((t.grid.logPoint_mono (Nat.zero_le _)).trans hu.1)
    (hu.2.trans (t.grid.logPoint_mono (h.prior _ hi)))
  have ht : t.Shot x := ⟨hl,hr⟩
  exact ⟨ht,le_antisymm (h.toPadPrefix.face p ht le_rfl) (t.grid.first_le hu.2)⟩

theorem Prefix.stages (h : Prefix s t) (h₁ : s.Room w) (h₂ : t.Room w)
    (hj : j < s.grid.k) : h₁.stage j = h₂.stage j := h.pre _ hj h₁.pos w.2.1

theorem Prefix.potential (h : Prefix s t) (h₁ : s.Room w) (h₂ : t.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) : s.potentialAt j w z = t.potentialAt j w z := by
  rw [h₁.potential,h₂.potential,h.stages h₁ h₂ hj]

end Gauge
end Critical.Shield.Method.Vary

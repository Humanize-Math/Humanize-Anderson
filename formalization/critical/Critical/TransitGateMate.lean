import Critical.TransitGateSync

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateMateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {b : Course (Space Ω) m.half}

/-- A physical mesh and the extended mesh at half speed use the same
operator before every insertion of the shorter mesh. -/
structure GateMate (a : Course (Space Ω) m) (b : Course (Space Ω) m.half) : Prop where
  cutoff : a.i = b.i
  symbol : a.a = b.a
  shared : ∀ j < a.r.k, j ≤ b.r.k ∧ a.r.arc j ⊆ b.r.arc j ∧
    a.r.logPoint j = b.r.logPoint j ∧ a.pre j = b.pre j

theorem gate_mate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {ρ : Cutoff} (c x : ℝ)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊ρ.length⌋₊:ℝ))
    (g : Mesh q.setup N (micro L B ρ)) (h : Mesh q.half.setup M (micro L B ρ))
    (hl : M ≤ 2*N) :
    GateMate (physical W φ m L B N ρ c x hG hn g) (physical W φ m.half L B M ρ c x hG hn h) :=
  ⟨rfl,rfl,fun _ hj => ⟨(Half.common g h hl hj).1,Half.included g h hl hj,Half.left g h hl hj,
    Half.pre (W := W) (m := m) (s₁ := h) hl hj⟩⟩

namespace GateMate
variable (h : GateMate a b)
include h

theorem shared_height (hj : j < a.r.k) (t : ℝ) :
    heightAt a P j t = heightAt b P j t := by
  unfold heightAt courseField
  rw [h.symbol,(h.shared _ hj).2.2.2]

theorem first (hk : 0 < a.r.k) :
    let j := b.r.firstFace (a.r.logPoint a.r.k)
    j < a.r.k ∧ Face a (a.r.logPoint a.r.k) j ∧ Face b (a.r.logPoint a.r.k) j := by
  let i := a.r.k-1
  have hi : i < a.r.k := Nat.sub_lt hk Nat.one_pos
  have he : i+1 = a.r.k := Nat.sub_add_cancel hk
  have ht := a.r.arc_right i
  rw [he] at ht
  have hu := (h.shared i hi).2.1 ht
  have hj := (b.r.first_le hu.2).trans_lt hi
  obtain ⟨hj',ha⟩ := b.r.first_spec
    ((b.r.logPoint_mono (Nat.zero_le _)).trans hu.1) (hu.2.trans (b.r.log_terminal _))
  refine ⟨hj,⟨hj.le,a.r.log_terminal _,?_⟩,hj',ha⟩
  rcases (show b.r.firstFace (a.r.logPoint a.r.k) + 1 ≤ a.r.k from hj).eq_or_lt with he|hl
  · exact a.r.logPoint_mono he.ge
  rw [(h.shared _ hl).2.2.1]
  exact ha.2

theorem bounds (ht : a.r.logPoint a.r.k ≤ y)
    (hh : ∀ j ≤ b.r.k, ∀ t ∈ b.r.arc j, t ≤ y →
      |heightAt b P j t| ≤ (29/20*R)*b.i.variance) :
    ∀ j < a.r.k, ∀ t ∈ a.r.arc j, |heightAt a P j t| ≤ (29/20*R)*a.i.variance := by
  intro j hj t hmem
  rw [h.shared_height hj,h.cutoff]
  exact hh _ (h.shared _ hj).1 _ ((h.shared _ hj).2.1 hmem)
    (hmem.2.trans ((a.r.log_terminal _).trans ht))

end GateMate

theorem Gauge.mate (v : Gauge W φ m B M) (g : Gauge W φ m.half B M) (z : State) :
    GateMate (v.sample z) (g.sample z) := by
  let p := record v.pos z
  exact gate_mate W φ m p.c (p.i.y*Real.sqrt p.G.det/p.i.length-1)
    (matrixCube_of_upper p.symm p.cube) (v.start z).good.2.1.1 (v.mesh z) (g.mesh z)
    (by linarith only [v.pos])

end Critical.Shield.Method.Vary


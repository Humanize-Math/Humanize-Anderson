import Critical.RadialCompareCausal
import Critical.RadialCompareJumps

/-! The shorter schedule may be used for the old terminal measurement.
At the common radius either branch may have decided to insert. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B L J τ : ℝ} {q : Plan β} {m : Method q.setup}
  {a b : Course (Space Ω) m} {i j : ℕ} {u x y R A : ℝ}


structure Sync (a b : Course (Space Ω) m) : Prop where
  input : a.i = b.i
  start : a.τ = b.τ
  symbol : a.a = b.a
  phase : ∀ i, (∀ l ≤ i, a.r.t l = b.r.t l) → a.pre i = b.pre i

namespace Sync

theorem physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (L B : ℝ) (i : Cutoff) (c x y : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro L B i)) (p : Mesh q.setup M (micro L B i)) :
    Sync (Alarm.physical W φ m L B N i c x hG hn r)
      (Alarm.physical W φ m L B M i c y hG hn p) :=
  ⟨rfl,rfl,rfl,fun _ he => phases hn (matrixHeat G hG)
    (Seed.sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)) W m (r := r) (p := p) he⟩

private theorem meshes {τ' : ℝ} (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (he : τ = τ') (hj : j ≤ r.k) (hx : x ∈ r.arc j) (hu : x ≤ p.logPoint p.k) :
    ∃ i ≤ j, i ≤ p.k ∧ (∀ l ≤ i, r.t l = p.t l) ∧ x ∈ r.arc i ∧ x ∈ p.arc i := by
  subst τ'
  exact r.aligned p hj hx hu

theorem common (h : Sync a b) (hjump : Tie a P)
    (hj : j ≤ a.r.k) (hs : priorSafe a P j) (hx : x ∈ a.r.arc j)
    (hu : x ≤ b.r.logPoint b.r.k) :
    ∃ i ≤ b.r.k, x ∈ b.r.arc i ∧ |heightAt a P j x - heightAt b P i x| ≤ a.i.variance := by
  obtain ⟨i,hi,hi',he,hx',hu'⟩ := meshes a.r b.r h.start hj hx hu
  have hh : heightAt a P i x = heightAt b P i x := by
    unfold heightAt courseField
    rw [h.symbol,h.phase i he]
  exact ⟨i,hi',hu',hh ▸ hjump j hj hs i hi x hx' hx⟩

end Sync

def OldRadial (b : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R : ℝ) :=
  ∀ i ≤ b.r.k, ∀ t ∈ b.r.arc i,
    Nonempty (Cap.Radial R b.i.variance (heightAt b P i t)
      (heightAt b P b.r.k (b.r.logPoint b.r.k))
      (Real.exp (2*(b.r.logPoint b.r.k-t))))

theorem OldRadial.of_stop (h : RadialBound b P R A)
    (hh : Stop b P (A*b.i.variance) b.r.k (b.r.logPoint b.r.k)) : OldRadial b P R := by
  intro i hi t ht
  exact (h _ _ hh).2 i hi t ht (ht.2.trans (b.r.log_terminal _))

theorem Sync.transfer (h : Sync a b) (hjump : Tie a P)
    (ho : OldRadial b P R) (hy : b.r.logPoint b.r.k = y)
    (hc : Cap.Hold R u (heightAt b P b.r.k (b.r.logPoint b.r.k)) a.i.variance)
    (he : hc.a₁ = heightAt b P b.r.k (b.r.logPoint b.r.k)) :
    Nonempty (Transfer a P R A u y) := by
  subst y
  have hR : 40 ≤ R := by
    obtain ⟨e⟩ := ho _ le_rfl _ (b.r.arc_left _)
    linarith only [e.nonneg,e.large]
  have hv := a.i.variance_pos
  refine ⟨⟨_,hc,he,?_,?_⟩⟩
  · intro j t hs hp ht
    obtain ⟨i,hi,hu,hh⟩ := h.common hjump hs.bound hp hs.inside ht
    have hu' := ho i hi t hu
    rw [← h.input] at hu'
    exact ⟨_,_,hu',hh.trans (le_mul_of_one_le_left hv.le (by linarith only [hR]))⟩
  intro j t hs hp i hi hx _
  obtain ⟨l,hl,hu,hh⟩ := h.common hjump (hi.trans hs.bound) (fun k hk =>
    hp k (hk.trans_le hi)) hx le_rfl
  have hu' := ho l hl _ hu
  rw [sub_self,mul_zero,Real.exp_zero,← h.input] at hu'
  refine (abs_sub_le _ (heightAt b P l (b.r.logPoint b.r.k)) _).trans
    ((add_le_add hh hu'.some.at_one).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hR hv.le]


end Critical.Shield.Method.MeanPath

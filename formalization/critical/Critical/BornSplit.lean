import Critical.BornRecord
import Critical.BornClampOp

/-! Exact decomposition on the original sequence of white noises. The
zeroth mask sum is empty if the observation precedes the first alarm. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance bornSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance bornSplitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))


def appliedClip (z : ℕ → Ω) : UnitTorusL2 :=
  let y := m.physicalContact W φ q p r h u ht hp hd
  Density.clipOperator φ (Seed.copy W 0) p.i B y.S z
    (Born.trial (y.a.shortGreen y.s) (freeNoise φ (Seed.copy W 0) p.i p.g z) oneMode)

theorem split_insertions (z : ℕ → Ω) :
    let y := m.physicalContact W φ q p r h u ht hp hd
    insertionWave φ (Seed.copy W 0) p.i y p.g p.c z =
      m.appliedClip W φ q p r h ht hp hd u z -
        ∑ j ∈ Finset.range u.k, m.appliedLayer W φ q p r h ht hp hd u j z := by
  intro y
  let V := Seed.copy W 0
  let f := Born.trial (y.a.shortGreen y.s) (freeNoise φ V p.i p.g z) oneMode
  let A (j : ℕ) := (m.reached W φ q p r h j).start.V z
  let l := m.appliedLayer W φ q p r h ht hp hd u
  have he (j) : l j z = (y.S:ℂ) • A (j+1) f - (y.S:ℂ) • A j f := by
    change (y.S:ℂ) • (A (j+1) f - A j f) = _
    rw [smul_sub]
  have hs : (∑ j ∈ Finset.range u.k, l j z) = (y.S:ℂ) • A u.k f - (y.S:ℂ) • A 0 f := by
    simp_rw [he]
    exact Finset.sum_range_sub (fun j => (y.S:ℂ) • A j f) u.k
  have hi : A 0 = -initialEffectivePotential B p.i.strength p.i.ε (p.c-1)
      (φ.sample V p.i.ε z) := m.initial_potential W φ q p r h z
  change (y.S:ℂ) • (-A u.k - freeNoise φ V p.i p.g z + massDrift p.c) f =
    Density.clipOperator φ V p.i B y.S z f - ∑ j ∈ Finset.range u.k, l j z
  rw [hs,hi,← Density.clip_subtract]
  change (y.S:ℂ) • (-A u.k - freeNoise φ V p.i (coupling p.i.strength p.i.ε) z + massDrift p.c) f = _
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,smul_add,smul_sub,smul_neg]
  abel

end Critical.Shield.Method

import Critical.ShortRunWide
import Critical.ShortRunTimes
import Critical.JointRates

/-! Simultaneous exclusion for all insertions after the first short
observation, including those beyond the second one. The exceptional set does not depend on any input vector. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout Shield.Alarm Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))


structure Quiet (ω : Ω × ℝ) : Prop where
  order : y.m ≤ y'.m
  apart : ∀ i, y.m ≤ i → i < y'.m → ∀ x ∉ outerBall N w, ∀ u ∈ shortBall N w,
    Real.sqrt (b.layers.layer i).t/10 ≤ dist x u
  silent : ∀ i, y.m ≤ i → i < y'.m → ∀ v : UnitTorusL2,
    (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ outerBall N w → v x = 0) →
      (b.layers.layer i).K (fun _ => true) ω v = 0

  radii : ∀ i, y.m ≤ i → i < b.layers.k → w ≤ Real.sqrt (b.layers.layer i).t
  wide : ∀ i, i < b.layers.k → ∀ v : UnitTorusL2,
    (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ outerBall N (Real.sqrt (b.layers.layer i).t) →
      v x = 0) → (b.layers.layer i).K (fun _ => true) ω v = 0

def MostlyQuiet : Prop :=
  ∃ E : Set (Ω × ℝ), MeasurableSet E ∧
    (normalProduct P : Measure (Ω × ℝ)).real E ≤ Real.exp (-(b.β/2)*N) ∧
    ∀ ω ∉ E, y.Quiet y' ω

end Critical.ShortTest.ShortAt


namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


open Alarm

theorem experiment_quiet (hc : ShortCost q.setup (scale j))
    {w : ℝ} (hw : 0 < w) {k l : ℕ} (hkl : k ≤ l) (hk : r.Holds w k)
    (hl : r.Holds ((scale j)^(1/50:ℝ)*w) l) :
    (m.shortObservation W φ d q p h hv ha r hp hw hk).MostlyQuiet
      (m.shortObservation W φ d q p h hv ha r hp (mul_pos
        (Real.rpow_pos_of_pos (scale_pos j) _) hw) hl) := by
  let gn := h.layers.1.good.2.1.1
  let b₀ := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let a := Readout.reference p
  let f := (m.rule W r a ⌊p.i.length⌋₊).paint r gn b₀
  let z := m.earlier_tests W φ ha (h.aux hv) h.range.grid.fits gn r
  let μ := (law P : Measure (Space Ω))
  refine ⟨wideSpill μ r f, wideSpill_meas f,?_,?_⟩
  · refine wideSpill_rare f hc ?_
    intro i hi u
    exact ((z.sites i hi).activation u).trans
      (deviation_small r i hi h.layers.1.hl h.layers.1.hb h.layers.1.high h.layers.1.offset hv.2)
  · intro ω ho
    have hr (i : ℕ) (h₁ : k ≤ i) (h₂ : i < r.k) : w ≤ Real.sqrt (r.t (i+1)) :=
      Real.le_sqrt_of_sq_le (hk.2.2.le.trans (r.increasing (Nat.succ_le_succ h₁) h₂))
    refine ⟨hkl,fun _ _ hi => short_separation hp.hn hw hl.1 hl.2.1 hi,?_,hr,
      fun _ hi => wide_silent f b₀ gn ho hi⟩
    intro i hi hi' v hv
    have hu := hi'.trans hl.1
    refine wide_silent f b₀ gn ho hu v ?_
    filter_upwards [hv] with x hx
    intro h'
    exact hx fun hx' => h' ((show dist x 0 ≤ 48*(scale j^4*w) from hx').trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr _ hi hu) (by positivity))
        (by norm_num)))

end Critical.Shield.Method

import Critical.ContactEighthLaw
import Critical.AlarmForceConnector

/-! Restore the probability estimate on the physical supply.
The radius at a contact section is exactly exp(-s). -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol



open Alarm.OffBall.Source Alarm.Mass

def NearPoints {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (t f z₁ K c : ℝ) :=
  SmallPoints (supply P) (courseField a j t) (Force.eighth t)
    (Real.exp t) a.i.length (roughThreshold f a.i.length 4) z₁ K c

theorem restore_points (u : SectionAt r) (x : ℝ) {f z₁ c : ℝ} :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.physicalContact W φ q p r h u ht hp hd
    NearPoints a P u.k (-u.s) f z₁ K c →
      SmallPoints (Seed.product P : Measure (ℕ → Ω)) y.field y.eighth
        (Real.sqrt y.S) N (roughThreshold f N 4) z₁ K c := by
  intro a y hs
  have he : a.i.length = N := p.size.length
  have hw : Real.sqrt y.S = Real.exp (-u.s) := Real.sqrt_sq (Real.exp_pos _).le
  unfold NearPoints at hs
  rw [he] at hs
  rw [hw]
  intro z hz i j hij
  let F (A : UnitTorusOperator) := physicalRoughKernelEnvelope y.eighth (Real.exp (-u.s)) A i j
  have hm {I : Type} [MeasurableSpace I] (U : I → UnitTorusOperator)
      (hu : ∀ g, Measurable (fun i => U i g)) : Measurable (F ∘ U) := by
    have hu' : Measurable (fun v => physicalHeatSmoothedKernel y.eighth (U v) (i,j)) :=
      (innerSL ℂ (physicalHeatVector y.eighth i)).measurable.comp (hu _)
    exact measurable_const.mul hu'.norm
  have hi := m.field_ident W φ q p r h ht hp hd u x F hm
  have h₀ := hi.measure_mem_eq
    (show MeasurableSet {v : ℝ | 3*z/4 < v} from measurableSet_lt measurable_const measurable_id)
  exact (congrArg ENNReal.toReal h₀).trans_le (hs z hz i j hij)

theorem supply_reduced {f z₁ c : ℝ} (hf : 0 < f) (hz : 0 < z₁) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) (x : ℝ),
      let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      let y := m.physicalContact W φ q p r h u ht hp hd
      NearPoints a P u.k (-u.s) f z₁ K c →
        y.ReducedPoint (Seed.product P) (le_refl (1/4:ℝ)) p.g := by
  obtain ⟨K,hK,hh⟩ := m.physical_reduced W φ q (L := L) (B := B) hf hz hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with N hn
  intro p r h ht hp hd u x a y hs
  exact hn p r h ht hp hd u (m.restore_points W φ q p r h ht hp hd u x hs)

end Critical.Shield.Method

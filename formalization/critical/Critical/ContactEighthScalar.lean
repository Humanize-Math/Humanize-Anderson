import Critical.ContactEighthSupply

/-! The mean and variance in the continuation test are moments
of the very same scalar observation on the noise supply. -/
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



open Alarm.Mass

theorem scalar_ident (u : SectionAt r) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.physicalContact W φ q p r h u ht hp hd
    IdentDistrib (Alarm.Kernel.constant y.field)
      (Alarm.Kernel.constant (courseField a u.k (-u.s)))
      (Seed.product P : Measure (ℕ → Ω)) (supply P) := by
  let e := torusOperatorMode 1 (0:Grid 4)
  refine m.field_ident W φ q p r h ht hp hd u x (fun A => (⟪e,A e⟫_ℂ).re) ?_
  intro I _ U hU
  exact Complex.continuous_re.measurable.comp ((innerSL ℂ e).measurable.comp (hU e))

theorem scalar_cost (u : SectionAt r) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.physicalContact W φ q p r h u ht hp hd
    let X := Alarm.Kernel.constant (courseField a u.k (-u.s))
    variance (Alarm.Kernel.constant y.field) (Seed.product P : Measure (ℕ → Ω)) =
        variance X (supply P) ∧
      (y.mean (Seed.product P) 0 0).re = radiusTime (-u.s)*(∫ z, X z ∂supply P) := by
  intro a y X
  have he := m.scalar_ident W φ q p r h ht hp hd u x
  refine ⟨he.variance_eq,?_⟩
  unfold Contact.mean
  simp_rw [y.entry_re]
  rw [integral_const_mul,integral_complex_ofReal,he.integral_eq,← Complex.ofReal_mul,
    Complex.ofReal_re]
  rfl

include ht hp hd in
theorem track_supply (x : ℝ) {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (he : t ∈ r.arc j) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    m.track W φ q p r h j t = radiusTime t *
      ∫ z, Alarm.Kernel.constant (courseField a j t) z ∂supply P := by
  have hv := (m.scalar_cost W φ q p r h ht hp hd (r.onArc hj he) x).2
  rw [m.track_value W φ q p r h ht hp hd hj he,hv]
  simp only [Mesh.onArc,neg_neg]

end Critical.Shield.Method

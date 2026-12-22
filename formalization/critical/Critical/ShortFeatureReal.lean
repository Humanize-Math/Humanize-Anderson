import Critical.ShortFeatureData
import Critical.ShortRunTimes

/-! The fields defining the short observations preserve the real
subspace at every sample of the enlarged noise space. -/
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


def RealField : Prop := ∀ ω, Seed.PreservesReal (y.U ω) ∧ Reflects (y.T ω)

theorem RealField.inverse {y : ShortAt b w} (h : y.RealField) (ω : Ω × ℝ) :
    Seed.PreservesReal (y.G ω) := by
  intro v
  have hh := (y.inverse ω).inverse_apply
    (unitTorusDomainConjugation ⟨y.G ω v,(y.inverse ω).inDomain v⟩)
  rw [(h ω).2,(y.inverse ω).apply_inverse] at hh
  exact hh.symm

theorem RealField.field {y : ShortAt b w} (h : y.RealField)
    (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (ω : Ω × ℝ) :
    Seed.PreservesReal ((y.random hw h₁ z).V ω) := by
  intro v
  change unitTorusL2Conjugation (((w^2:ℝ):ℂ) •
    (-y.U ω v + y.U ω (y.G ω (y.U ω v)))) = ((w^2:ℝ):ℂ) •
    (-y.U ω (unitTorusL2Conjugation v) + y.U ω (y.G ω (y.U ω (unitTorusL2Conjugation v))))
  simp only [unitTorusL2Conjugation_smul,Complex.conj_ofReal,map_add,map_neg,(h ω).1 _,h.inverse ω _]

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


open Alarm RealAxis.HeatSymbol

theorem experiment_real (w : ℝ)
    (y : ShortAt (experiment W φ d q m p h hv ha r hp) w) : y.RealField := by
  let G := matrixCube_of_upper p.symm p.cube
  let gn := h.layers.1.good.2.1.1
  let x := recordDefect p
  let a := Alarm.physical W φ m (L+1) B (scale j) p.i p.c x G gn r
  have ho : a.Origin W φ (L+1) B :=
    ⟨scale j,p.i,p.c,x,p.G,G,gn,r,h.range.grid.fits,h.layers.1,principal_of_valid d q p hv,
      point_mass p.size.length p.mass,hv.2,rfl⟩
  intro ω
  refine ⟨ho.real y.m ω,?_⟩
  have ht := ho.reflects y.m ω (time_pos (-Real.log w))
  have he : Screen.corr a.a (time (-Real.log w)) = a.a.L (-Real.log w) := by
    rw [time,Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg]
  unfold Local.op at ht
  rw [he] at ht
  exact ht

end Critical.Shield.Method

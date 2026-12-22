import PaperAlignment.SingleRecord
import Critical.AlarmReal
import Critical.RecordReality

/-! The changed reference leaves samplewise conjugation untouched.
The argument includes the last post-insertion face. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
  (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) (u : SectionAt r)
local notation "Y₀" => recordContact W φ m p r h ht hp hd u
variable (v : Reference (recordContact W φ m p r h ht hp hd u))

private theorem conjugate_row (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

private theorem correction_real {G : KineticMatrix} (hG : matrixCube G (1/8)) (s : ℝ) :
    PreservesReal ((matrixHeat G hG).L s) := by
  have he (k : Grid 4) : matrixSymbol G (-k) = matrixSymbol G k := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate_row,HeatSymbol.L,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    conjugate_row,map_mul,Complex.conj_ofReal]
  simp only [matrixHeat,he]

theorem recorded_real (ω : Space Ω) : PreservesReal (v.changed.field ω) := by
  have h₀ : PreservesReal ((Y₀).b.V ω) :=
    m.prior_real p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 u.k W φ ω
  have h₁ : PreservesReal (v.heat.L (Y₀).s) := correction_real v.cube _
  have h₂ : PreservesReal ((Y₀).a.L (Y₀).s) :=
    correction_real (matrixCube_of_upper p.symm p.cube) _
  have hh : PreservesReal (v.changed.b.V ω) := by
    change PreservesReal ((Y₀).b.V ω + (v.heat.L (Y₀).s - (Y₀).a.L (Y₀).s))
    apply h₀.add
    intro f
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub,h₁,h₂]
  have hm : v.changed.b.ref.D = p.kinetic.D :=
    v.changed.principal.trans (matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube)).symm
  have h₂' : PreservesReal (v.changed.a.L v.changed.s) := h₂
  have hc (f : UnitTorusDomain) :
      v.changed.T ω (unitTorusDomainConjugation f) = unitTorusL2Conjugation (v.changed.T ω f) := by
    rw [Contact.T,screened_apply,screened_apply,Sample.apply,Sample.apply,
      hm,p.kinetic_real,map_add,map_add,hh,h₂'] <;> rfl
  have hi : PreservesReal (v.changed.G ω) := by
    intro f
    have hg := (v.changed.inverse ω).inverse_apply
      (unitTorusDomainConjugation ⟨v.changed.G ω f,(v.changed.inverse ω).inDomain f⟩)
    rw [hc,(v.changed.inverse ω).apply_inverse] at hg
    exact hg.symm
  intro f
  simp only [Contact.field,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_neg,map_add,hh _,hi _]

end Critical.Shield.Reset.Comparison
end

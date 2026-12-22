import Critical.AnnulusStrongGood
import Critical.AlarmRealVector
import Critical.TangentFlowHermitian
import Critical.MeterSandwich

/-! A perturbation by real Gaussian coordinates remains real after every insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance annularJointRealBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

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




namespace Room.LoopReflection

theorem conjugate_mode (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

theorem even_matrix (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

variable (h : s.Room w)
local instance annularJointRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularJointRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
 
private theorem multiplication_real (F : Field) (hf : ∀ x, conj (F x) = F x) :
    PreservesReal (multiplication F) := by
  intro f
  change unitTorusL2Conjugation (torusMultiplication F f) =
    torusMultiplication F (unitTorusL2Conjugation f)
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusMultiplication F f),
    unitTorusL2Conjugation_coe f,torusMultiplication_coe F f,
    torusMultiplication_coe F (unitTorusL2Conjugation f)] with x hx hy hz ht
  rw [hx,hz,ht,hy,map_mul,hf]

theorem real_increment (s : Gauge W φ m B A) (j : ℕ) (u : C(UnitTorus,ℝ)) :
    PreservesReal (s.update j u) := by
  let V := Complex.ofRealCLM.compLeftContinuousCompact UnitTorus u
  have hh : PreservesReal (multiplication V) := multiplication_real _ (fun x =>
    Complex.conj_ofReal (u x))
  exact (PreservesReal.heat
    (div_pos (s.grid.pos (j+1)) (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable (s.grid.t (j+1))) (Seed.χ_range (s.grid.t (j+1)))).correction
    hh q.setup.M (s.grid.t (j+1))

theorem jet_real (v : Input) (Z : (ℕ → Ω) → Scales A) (j : ℕ) (z : ℕ → Ω) :
    PreservesReal (h.jet v Z j z) := by
  induction j with
  | zero =>
    change PreservesReal (h.initialJet v Z z)
    refine multiplication_real _ fun x => ?_
    simp only [rawJet,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,Complex.real_smul,retain_apply,map_add,map_sub,map_mul,
      Complex.conj_ofReal,map_one]
  | succ i ih =>
    exact ih.add (real_increment s i (h.maskRate i z v (h.jet v Z i z)))

theorem real_screened (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) : Reflects ((h.contact hj hy).T z) := by
  let d := matrixKinetic h.data.G h.cube
  let a := h.contact hj hy
  have hh (u) : unitTorusL2Conjugation (d.G u) = d.G (unitTorusL2Conjugation u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold d matrixKinetic
    rw [conjugate_mode,symbolGreen_repr,symbolGreen_repr,conjugate_mode,even_matrix,map_mul,
      map_inv₀,Complex.conj_ofReal]
  have hc : PreservesReal (a.a.L a.s) := by
    intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [conjugate_mode,RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,conjugate_mode,map_mul,Complex.conj_ofReal,
      show a.a.ω (-k) = a.a.ω k from even_matrix h.data.G k]
  have hr : PreservesReal ((h.stage j).V (restore W z)) :=
    ((m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).paint s.grid
      s.rolling_good.2.1.1 h.source).real_start s.grid s.rolling_good.2.1.1 h.source
      (restore W z) (PreservesReal.clip B h.data.i.strength h.data.i.ε (h.data.c-1)
        (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z))) j
  intro u
  change a.T z (unitTorusDomainConjugation u) = unitTorusL2Conjugation (a.T z u)
  rw [Contact.T,RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply]
  change ((h.stage j).A (restore W z)) (unitTorusDomainConjugation u) +
    a.a.L a.s (unitTorusL2Conjugation u) =
    unitTorusL2Conjugation (((h.stage j).A (restore W z)) u + a.a.L a.s u)
  rw [Sample.apply,Sample.apply,map_add,map_add,hr,h.kinetic_stage j,hc]
  change d.D (unitTorusDomainConjugation u) + (h.stage j).V (restore W z)
    (unitTorusL2Conjugation u) + a.a.L a.s (unitTorusL2Conjugation u) = _
  congr 2
  have he : unitTorusDomainConjugation u =
      ⟨d.G (unitTorusL2Conjugation (d.D u)),d.inv.inDomain _⟩ := by
    apply Subtype.ext
    change unitTorusL2Conjugation u = d.G (unitTorusL2Conjugation (d.D u))
    rw [← hh,d.inv.inverse_apply]
  rw [he]
  exact d.inv.apply_inverse _

theorem real_inverse (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) : PreservesReal ((h.contact hj hy).G z) := by
  let a := h.contact hj hy
  intro v
  have hh := (a.inverse z).inverse_apply
    (unitTorusDomainConjugation ⟨a.G z v,(a.inverse z).inDomain v⟩)
  rw [real_screened h hj hy z,(a.inverse z).apply_inverse] at hh
  exact hh.symm


theorem real_field (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) : PreservesReal ((h.contact hj hy).field z) := by
  let a := h.contact hj hy
  have hr : PreservesReal (a.b.V z) :=
    ((m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).paint s.grid
      s.rolling_good.2.1.1 h.source).real_start s.grid s.rolling_good.2.1.1 h.source
      (restore W z) (PreservesReal.clip B h.data.i.strength h.data.i.ε (h.data.c-1)
        (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z))) j
  have hg : PreservesReal (a.G z) := real_inverse h hj hy z
  intro f
  change unitTorusL2Conjugation (a.field z f) = a.field z (unitTorusL2Conjugation f)
  simp only [Contact.field,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_neg,map_add,hr _,hg _]

end Room.LoopReflection
end Gauge
end Critical.Shield.Method.Vary

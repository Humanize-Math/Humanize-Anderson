import Critical.RecordReality
import Critical.NodeMass
import Critical.CollarDirection
import Critical.CollarShift

/-! The adjoint test uses the conjugate of the same reference
solution. No second factor from the overlap is needed. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (c : Sample Z) (ω : Z) (σ : ℝ)

def Reflects (A : Hamiltonian) : Prop :=
  ∀ u, A (unitTorusDomainConjugation u) = unitTorusL2Conjugation (A u)

theorem reflect_base (h : Reflects (c.A ω)) (u : UnitTorusDomain) :
    base c ω (-σ) (unitTorusDomainConjugation u) =
      unitTorusL2Conjugation (base c ω σ u) := by
  change c.A ω (unitTorusDomainConjugation u) -
    (Complex.I*((-σ:ℝ):ℂ)) • unitTorusL2Conjugation (u:UnitTorusL2) =
    unitTorusL2Conjugation (c.A ω u - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2))
  rw [h,map_sub,unitTorusL2Conjugation_smul,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_neg,neg_mul,mul_neg]

theorem reflect_norm (hf : ∀ u, P (unitTorusL2Conjugation u) = unitTorusL2Conjugation (P u))
    (u : UnitTorusL2) : ‖P (unitTorusL2Conjugation u)‖ = ‖P u‖ := by
  rw [hf]
  have he := congrArg Complex.re (unitTorusL2Conjugation_inner (P u) (P u))
  rw [Complex.conj_re] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact he

theorem response_real {φ : UnitTorusMollifier} {ε r w : ℝ} {z : UnitTorus}
    {hε : 0 < ε} (d : Response φ hε z r w) (u : UnitTorusL2) :
    d.P (unitTorusL2Conjugation u) = unitTorusL2Conjugation (d.P u) :=
  (unitTorusL2Conjugation_torusMultiplication d.root (fun _ => Complex.conj_ofReal _) u).symm

end Critical.Collar.Node

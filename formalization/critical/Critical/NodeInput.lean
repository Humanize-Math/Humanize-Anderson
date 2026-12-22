import Critical.NodeReflect
import Critical.NodeSingle

/-! The two sources of the scalar comparison, with the original
normalization of the node inverse. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (c : Sample Z) (ω : Z)
  {σ d v : ℝ} {W : UnitTorusOperator} {E : Set UnitTorus}

structure Forward (A : Hamiltonian) (W R : UnitTorusOperator) (f : UnitTorusL2)
    (d : ℝ) : Prop where
  inverse : IsDomainInverse (drive A W) R
  reality : ∀ g, W.adjoint (unitTorusL2Conjugation g) = unitTorusL2Conjugation (W g)
  constant : unitTorusL2Conjugation f = f
  positive : 0 < d

def reduced (d : ℝ) (R : UnitTorusOperator) := ((d^2:ℝ):ℂ)⁻¹ • R

theorem data (h : ∀ u, ‖P u‖^2 ≤ TraceOverlap.mass E u) (ht : 0 < t)
    (hv : d^2*v^2 = 2*t)
    (hc : Reflects (c.A ω)) (hp : ∀ u, P (unitTorusL2Conjugation u) = unitTorusL2Conjugation (P u))
    (hr : Forward (base c ω σ) W R f d) :
    let U := size E f (((d^2:ℝ):ℂ) • W) (reduced d R) d v
    ∃ y : Data c ω P t σ U, drive (base c ω σ) W y.u = f ∧
      drive (base c ω (-σ)) W.adjoint y.v = f := by
  intro U
  let u : UnitTorusDomain := ⟨_,hr.inverse.inDomain f⟩
  have he : drive (base c ω σ) W u = f := hr.inverse.apply_inverse f
  have h₀ : (u:UnitTorusL2) = ((d^2:ℝ):ℂ) • reduced d R f := by
    have hh := hr.positive
    rw [reduced,ContinuousLinearMap.smul_apply,smul_inv_smul₀
      (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hh).ne')]
  have h₁ : base c ω σ u = f - (((d^2:ℝ):ℂ) • W) (reduced d R f) := by
    rw [ContinuousLinearMap.smul_apply,← map_smul,← h₀]
    exact eq_sub_of_add_eq he
  obtain ⟨ha,hb⟩ := physical (W := ((d^2:ℝ):ℂ) • W) h ht hv _ h₀
  rw [← h₁] at hb
  refine ⟨⟨u,unitTorusDomainConjugation u,ha,?_,hb,?_⟩,he,?_⟩
  · exact (reflect_norm hp u).trans_le ha
  · rw [reflect_base c ω σ hc,reflect_norm hp]
    exact hb
  · change drive _ _ (unitTorusDomainConjugation u) = f
    rw [drive_apply,reflect_base c ω σ hc]
    change _ + W.adjoint (unitTorusL2Conjugation (u:UnitTorusL2)) = _
    rw [hr.reality,← map_add]
    exact (congrArg unitTorusL2Conjugation he).trans hr.constant

end Critical.Collar.Node

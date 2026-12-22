import Critical.ModePhysical
import Critical.PhysicalTerminal
import Critical.ResidualGreen
import Critical.SortModes

/-! An ordered measurable basis of the residual Hamiltonian, with an
independent translation by the Gaussian constant mode. -/
noncomputable section
namespace Critical
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace Modes

theorem measurable_at_index {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    {f : Z → ℕ → E} (hf : ∀ j, Measurable (fun z => f z j))
    {p : Z → ℕ} (hp : Measurable p) : Measurable (fun z => f z (p z)) := by
  have hm : Measurable (fun x : Z × ℕ => f x.1 x.2) :=
    measurable_from_prod_countable hf
  exact hm.comp (measurable_id.prodMk hp)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)

def physical (ω : Ω) : Hamiltonian :=
  fixedMassOperator 1 i.strength i.ε (-1) (residual φ W i ω)

def physicalResolver : Resolver (physical φ W i) where
  shift := offset φ W i
  ms := offset_measurable φ W i
  R := green φ W i
  mr := green_measurable φ W i
  source ω := ⟨green_positive φ W i ω,green_compact φ W i ω,green_injective φ W i ω⟩
  eqn ω := by
    have he : physical φ W i ω + ((offset φ W i ω:ℂ) • (1:Operator)).toLinearMap.comp
        UnitTorusDomain.subtype =
        fixedMassOperator 1 i.strength i.ε (offset φ W i ω-1) (residual φ W i ω) := by
      apply LinearMap.ext
      intro u
      rw [physical,LinearMap.add_apply,LinearMap.comp_apply,Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
        fixedMassOperator_apply,fixedMassOperator_apply]
      simp only [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one,sub_smul,neg_smul,
        sub_self,zero_smul,one_smul]
      abel
    rw [he]
    exact green_spec φ W i ω

end Modes

namespace TerminalSpectrum
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)

/-- All multiplicities, including ties in the absolute value, are allowed. -/
theorem selection_exists : Nonempty (Selection φ W i) := by
  let d := physicalResolver φ W i
  obtain ⟨p,hp,ho⟩ := measurable_sort d.energyAt d.mt d.mono d.diverges
  let b : ∀ ω, Elliptic.Basis i (residual φ W i ω) := fun ω =>
    { u := (d.source ω).basis (p ω)
      t := d.energyAt ω ∘ p ω
      ordered := ho ω
      mem := d.basis_mem ω (p ω)
      eig := d.basis_eig ω (p ω) }
  refine ⟨⟨b,fun j => measurable_at_index (f := d.energyAt) d.mt (hp j),?_⟩⟩
  intro j k
  have hm := measurable_at_index (f := fun ω => vector (d.R ω))
    (measurable_vector d.mr d.source) (hp j)
  change Measurable (fun ω => ⟪torusOperatorMode 1 k, (d.source ω).basis (p ω) j⟫_ℂ)
  simp only [Source.basis_apply]
  exact (innerSL ℂ (torusOperatorMode 1 k)).measurable.comp hm

def selected : Selection φ W i := (selection_exists φ W i).some
end TerminalSpectrum
end Critical

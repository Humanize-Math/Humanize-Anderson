import Critical.TensorGreen
import Critical.ModePhysical
import Critical.ResolverInverse
import Critical.UnitLevel

/-! Spectral data at unit damping for a family of masked elliptic operators.
The same shifted resolvent determines both the eigenbasis and the damped inverse. -/
noncomputable section
namespace Critical.Modes.Sample
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] (d : Sample Ω)

def basis (ω : Ω) : LowProject.Basis :=
  (d.resolver.source ω).basis (Equiv.refl ℕ)

def energy : Ω → ℕ → ℝ := d.resolver.energyAt

theorem mem (ω : Ω) (j : ℕ) : d.basis ω j ∈ UnitTorusDomain :=
  d.resolver.basis_mem ω (Equiv.refl ℕ) j

theorem eig (ω : Ω) (j : ℕ) :
    d.A ω ⟨d.basis ω j,d.mem ω j⟩ = (d.energy ω j : ℂ) • d.basis ω j :=
  d.resolver.basis_eig ω (Equiv.refl ℕ) j

theorem modes (j : ℕ) (k : Grid 4) :
    Measurable (fun ω => ⟪torusOperatorMode 1 k,d.basis ω j⟫_ℂ) := by
  simp only [basis,Source.basis_apply,Equiv.refl_apply]
  exact (innerSL ℂ (torusOperatorMode 1 k)).measurable.comp
    (measurable_vector d.resolver.mr d.resolver.source j)

theorem mt (j : ℕ) : Measurable (fun ω => d.energy ω j) :=
  d.resolver.mt j

def damped : Ω → Operator := d.resolver.damped 1

theorem damped_measurable : Measurable d.damped :=
  d.resolver.damped_measurable 1

theorem damped_spec (ω : Ω) :
    IsDomainInverse (d.A ω - Complex.I • UnitTorusDomain.subtype) (d.damped ω) := by
  simpa only [Complex.ofReal_one,mul_one] using
    d.resolver.damped_spec 1 zero_lt_one ω (d.basis ω) (d.energy ω) (d.mem ω) (d.eig ω)

theorem diag (ω : Ω) (j : ℕ) :
    d.damped ω (d.basis ω j) = ((d.energy ω j:ℂ)-Complex.I)⁻¹ • d.basis ω j := by
  have hn : (d.energy ω j:ℂ)-Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have h := (d.damped_spec ω).inverse_apply ⟨d.basis ω j,d.mem ω j⟩
  change d.damped ω (d.A ω ⟨d.basis ω j,d.mem ω j⟩ - Complex.I • d.basis ω j) =
    d.basis ω j at h
  rw [d.eig,← sub_smul,map_smul] at h
  exact ((congrArg (((d.energy ω j:ℂ)-Complex.I)⁻¹ • ·) h).symm.trans
    (inv_smul_smul₀ hn _)).symm

/-- Only the nuclearity and integrability of the differences are supplied
separately. Each mask uses its own measurable spectral decomposition. -/
def unitLevel (μ : Measure Ω) {n : ℕ} (d : Cells.Mask n → Sample Ω)
    (hn : ∀ x y ω, Nuclear ((d x).damped ω - (d y).damped ω))
    (hc : ∀ x y, Integrable (fun ω => nuc ((d x).damped ω - (d y).damped ω)) μ) :
    UnitLevel μ n where
  R x := (d x).damped
  v x := (d x).basis
  e x := (d x).energy
  modes x := (d x).modes
  eigen x := (d x).mt
  diag x := (d x).diag
  nuclear := hn
  cost := hc

end Critical.Modes.Sample

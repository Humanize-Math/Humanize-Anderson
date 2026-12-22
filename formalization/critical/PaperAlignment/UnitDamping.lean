import PaperAlignment.CollarReduced
import PaperAlignment.AveragePolynomial

/-! We use the unitary identification of the two L² spaces. Here r=d² and
t=w². The damping W is expressed in the new units. -/
noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {b c : Sample Ω} {ω : Ω}
  {P E W : UnitTorusOperator} {σ a t C K g x r v : ℝ}
  {M H : Hamiltonian} {χ : Cut}

def pull (r : ℝ) (W : UnitTorusOperator) : UnitTorusOperator := (↑(r⁻¹) : ℂ) • W

theorem pull_norm (hr : 0 < r) : ‖pull r W‖ = r⁻¹*‖W‖ := by
  rw [pull,_root_.norm_smul (↑(r⁻¹):ℂ) W,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]

theorem pull_dissipative (hr : 0 < r) (hw : Dissipative W σ) :
    Dissipative (pull r W) (σ/r) := by
  intro u
  rw [pull,ContinuousLinearMap.smul_apply,inner_smul_left,Complex.conj_ofReal,Complex.im_ofReal_mul,
    div_eq_mul_inv,mul_comm σ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw u) (inv_nonneg.mpr hr.le)

theorem pull_real (hw : RealShift W) : RealShift (pull r W) := by
  intro u
  rw [pull,ContinuousLinearMap.adjoint.map_smulₛₗ,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,hw u,Complex.conj_ofReal,Complex.coe_smul,Complex.coe_smul,map_smul]

theorem pull_loss (hr : 0 < r) (hs : 0 < σ) : loss (pull r W) (σ/r) = loss W σ := by
  rw [loss,loss,pull_norm hr]
  field_simp

theorem rescale_inverse {T : Hamiltonian} {R : UnitTorusOperator}
    (hr : 0 < r) (h : IsDomainInverse T R) :
    IsDomainInverse ((r:ℂ) • T) (pull r R) := by
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu (f : UnitTorusL2) : pull r R f ∈ torusFreeDomain 1 :=
    (torusFreeDomain 1).smul_mem _ (h.inDomain f)
  refine ⟨hu,?_,?_⟩
  · intro f
    change (r:ℂ) • T ((↑(r⁻¹) : ℂ) • (⟨R f,h.inDomain f⟩:UnitTorusDomain)) = f
    rw [map_smul,h.apply_inverse,Complex.ofReal_inv,smul_inv_smul₀ hc]
  · intro u
    change (↑(r⁻¹) : ℂ) • R ((r:ℂ) • T u) = _
    rw [map_smul,h.inverse_apply,Complex.ofReal_inv,inv_smul_smul₀ hc]

def scaled (b : Sample Ω) (ω : Ω) (P : UnitTorusOperator) (g t r : ℝ)
    (W : UnitTorusOperator) (x : ℝ) :=
  pull r (general b ω P (g/t) (pull r W) x)

theorem scaled_spec (hr : 0 < r) (ht : 0 < t) (hg : 0 < g) (hs : 0 < σ)
    (hw : Dissipative W σ) :
    IsDomainInverse (add ((r:ℂ) • pencil b ω P (g/t) 0 x) W) (scaled b ω P g t r W x) ∧
    ‖scaled b ω P g t r W x‖ ≤ σ⁻¹ := by
  obtain ⟨hi,hn⟩ := general_spec b ω P x (div_pos hg ht) (div_pos hs hr) (pull_dissipative hr hw)
  have he : add ((r:ℂ) • pencil b ω P (g/t) 0 x) W =
      (r:ℂ) • damped b ω P (g/t) (pull r W) x := by
    have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    ext u : 1
    change (r:ℂ) • _ + W u = (r:ℂ) • (_ + (↑(r⁻¹) : ℂ) • W u)
    rw [smul_add,Complex.ofReal_inv,smul_inv_smul₀ hc]
  rw [he,scaled,pull_norm hr]
  exact ⟨rescale_inverse hr hi,(mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)⟩

end Critical.Collar.Units

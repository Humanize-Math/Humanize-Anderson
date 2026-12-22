import Critical.CollarEnergy
import Critical.CollarChange
import Critical.CollarResidual

/-! The cutoff estimates are imposed on the refreshed, unshifted
Hamiltonian alone. All real displacements on the allowed interval
then share the same cutoff and constants. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b c : Sample Z) (ω : Z)
  (P : UnitTorusOperator) (t a σ x : ℝ)

theorem scalar_energy (u : UnitTorusDomain) :
    energy (base b ω σ) t u = energy (b.A ω) t u := by
  simp only [energy,base,LinearMap.sub_apply,LinearMap.smul_apply,Submodule.subtype_apply,
    inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re,← Complex.ofReal_pow]

theorem shift_apply (u : UnitTorusDomain) :
    pencil b ω P a σ x u =
      base b ω σ u - ((x*a:ℝ):ℂ) • P.adjoint (P u) := by
  change base b ω σ u + (-(x*a):ℂ) • P.adjoint (P u) = _
  rw [Complex.ofReal_mul,neg_smul,sub_eq_add_neg]

theorem shift_energy (u : UnitTorusDomain) :
    energy (pencil b ω P a σ x) t u =
      energy (b.A ω) t u - t*(x*a)*‖P u‖^2 := by
  rw [← scalar_energy b ω t σ u,energy,energy,shift_apply,inner_sub_left,inner_smul_left,
    Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,Complex.sub_re,
    Complex.re_ofReal_mul]
  have hh : (⟪P u,P u⟫_ℂ).re = ‖P u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hh]
  ring

theorem scalar_comm (χ : Cut)
    (he : ∀ u v : UnitTorusDomain,
      ⟪(u:UnitTorusL2),(χ v:UnitTorusL2)⟫_ℂ = ⟪(χ u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ)
    (u z : UnitTorusDomain) :
    comm (boost (b.A ω) t) χ u z = (t:ℂ)*comm (base b ω σ) χ u z := by
  simp only [comm,boost,base,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    Submodule.subtype_apply,inner_add_left,inner_sub_left,inner_smul_left,
    Complex.conj_ofReal,he u z]
  ring

variable {P t} {K : ℝ}

structure Geometry (M : Readout.Hamiltonian) (P : UnitTorusOperator) (t C K : ℝ) where
  zone : Zone M P t C
  ext : Cut
  square : zone.Square
  compatible : zone.Compatible
  multiplier : EnergyCut (boost M t) ext K
  support : ∀ u z, comm (boost M t) ext u z = comm (boost M t) ext u (zone.cut z)
  self : ∀ u v : UnitTorusDomain,
    ⟪(u:UnitTorusL2),(ext v:UnitTorusL2)⟫_ℂ = ⟪(ext u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ
  inside : ∀ u : UnitTorusDomain, ‖(u:UnitTorusL2)-(ext u:UnitTorusL2)‖ ≤ ‖P u‖
  outside : ∀ u, ‖P (ext u)‖ ≤ ‖P u‖

def Geometry.Same (r : Geometry A P t C K) (B : Readout.Hamiltonian) :=
  (∀ u, B (r.zone.cut u) = A (r.zone.cut u)) ∧ ∀ u, B (r.ext u) = A (r.ext u)

end Critical.Collar

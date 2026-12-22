import Critical.CollarEnergy
import Critical.CollarCommute
import Critical.DecayUniform

/-! Recover IMS by using the positive weight 1 + θ. Adding the
identity to the cutoff leaves the quadratic localization error
unchanged. This avoids separate kernel estimates for every cutoff. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ContinuousMap
variable {θ : Cut} {ψ : C(UnitTorus,ℝ)} {w D k : ℝ}

def defect (A : Readout.Hamiltonian) (θ : Cut) (u : UnitTorusDomain) :=
  (⟪A (θ u),(θ u:UnitTorusL2)⟫_ℂ).re -
    (⟪A u,(θ (θ u):UnitTorusL2)⟫_ℂ).re

def Regular (A : Readout.Hamiltonian) (θ : Cut) (t D : ℝ) :=
  ∀ u : UnitTorusDomain, t*defect A θ u ≤ D*‖(u:UnitTorusL2)‖^2

theorem ims {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (he : Decay.Error A ψ B)
    (hm : ∀ u : UnitTorusDomain, Decay.weight ψ u = (u:UnitTorusL2)+(θ u:UnitTorusL2))
    (hf : ∀ u : UnitTorusDomain, ‖(θ u:UnitTorusL2)‖ ≤ ‖(u:UnitTorusL2)‖)
    (u : UnitTorusDomain) :
    defect A θ u ≤ 4*B*‖(u:UnitTorusL2)‖^2 := by
  have hh := he u (u+θ u) (hm u).symm
  have hs' : (⟪A (θ u),(u:UnitTorusL2)⟫_ℂ).re = (⟪A u,(θ u:UnitTorusL2)⟫_ℂ).re := by
    rw [hs,← inner_conj_symm,Complex.conj_re]
  have hw : Decay.weight ψ ((u+θ u:UnitTorusDomain):UnitTorusL2) =
      (u:UnitTorusL2) + (θ u:UnitTorusL2) + ((θ u:UnitTorusL2) + (θ (θ u):UnitTorusL2)) := by
    rw [Submodule.coe_add,map_add,hm,hm]
  rw [← Decay.weight_sym,hw] at hh
  simp only [map_add,Submodule.coe_add,inner_add_left,inner_add_right,Complex.add_re,hs'] at hh
  have hn := (norm_add_le (u:UnitTorusL2) (θ u:UnitTorusL2)).trans (add_le_add le_rfl (hf u))
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hb
  unfold defect
  linarith only [hh,hl]

theorem regular {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z)
    {G : KineticMatrix} (hG : matrixCube G (1/8))
    (href : b.ref.D = (matrixKinetic G hG).D)
    (hv : Decay.Prepared (b.V ω) w D) (hd : 0 ≤ D)
    (hψ : Decay.Gauge ψ k) (hk : 4*k*w ≤ 1)
    (hm : ∀ u : UnitTorusDomain, Decay.weight ψ u = (u:UnitTorusL2)+(θ u:UnitTorusL2))
    (hf : ∀ u : UnitTorusDomain, ‖(θ u:UnitTorusL2)‖ ≤ ‖(u:UnitTorusL2)‖) :
    Regular (b.A ω) θ (w^2) (4*(6+D)*(k*w)^2) := by
  have he := Decay.kinetic hG hψ.smooth hψ.nonneg hψ.jet
  rw [← href] at he
  have hu := he.add (hv hψ hk) (b.symm ω) (b.apply ω)
  intro u
  exact (mul_le_mul_of_nonneg_left (ims (by positivity) (b.symmetric ω) hu hm hf u)
    (sq_nonneg _)).trans_eq (by ring)

end Critical.Collar

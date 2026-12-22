import Critical.RingsShape

/-! Locality of the massive, anisotropic kinetic form confines its
localization error to a collar with a strict inner radius. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsKineticInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

namespace Gate
variable (d : Gate z s B) (u : UnitTorusDomain)

private theorem positive (D : Modes.Kinetic) : Positive (boost D.D 1) := by
  constructor
  · intro u v
    simp only [boost,LinearMap.add_apply,LinearMap.smul_apply,Submodule.subtype_apply,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,map_ofNat,D.symm]
  · intro u
    rw [boost_diag,Collar.energy]
    linarith only [D.lower u,sq_nonneg ‖(u:UnitTorusL2)‖]

private theorem comm_eq (A : Hamiltonian) (v : UnitTorusDomain) :
    comm (boost A 1) d.p.cut u v = comm A d.p.cut u v := by
  simp only [Collar.comm,boost,LinearMap.add_apply,LinearMap.smul_apply,Submodule.subtype_apply,
    inner_add_left,inner_smul_left,Complex.ofReal_one,map_one,one_mul,d.p.self]
  abel

theorem commute : d.b.cut (d.p.cut u) = d.p.cut (d.b.cut u) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [d.b.ae (d.p.cut u),d.p.ae (d.b.cut u),d.p.ae u,d.b.ae u] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  ring

theorem kinetic_local (hG : matrixCube G (1/8)) :
    defect (matrixKinetic G hG).D d.p.cut u =
      defect (matrixKinetic G hG).D d.p.cut (d.b.cut u) := by
  let D := matrixKinetic G hG
  have hp := positive D
  obtain ⟨w,hw,hl⟩ := d.lip
  have hs (a b : ℝ) (hh : a+1 ≤ b) : Collar.Separate D.D d.q a b :=
    fun u v hu hv => Decay.Separate.kinetic (q:=d.q) (w:=w) (a:=a) (b:=b)
      ⟨hw,hl,hh,hu,hv⟩ hG
  have he := local_comm d.switch d.band hp
    ((hs 2 3 (by norm_num)).shift (by norm_num) 1) ((hs 4 5 (by norm_num)).shift (by norm_num) 1)
  have hc : comm (boost D.D 1) d.p.cut u (d.p.cut u) =
      comm (boost D.D 1) d.p.cut (d.b.cut u) (d.p.cut (d.b.cut u)) := by
    rw [he u,d.commute,flip_comm hp,he _ u,← flip_comm hp]
  rw [d.comm_eq,d.comm_eq] at hc
  change defect D.D d.p.cut u = defect D.D d.p.cut (d.b.cut u)
  unfold defect
  have hh := congrArg Complex.re hc
  simp only [Collar.comm,Complex.sub_re] at hh
  linarith only [hh]

theorem kinetic (hs : 0 < s) (hG : matrixCube G (1/8)) :
    s^2*defect (matrixKinetic G hG).D d.p.cut u ≤
      24*B^2*(mass z (128*s) u - mass z s u) := by
  rw [d.kinetic_local u hG]
  have h := d.p.gauge d.pos
  have he := Decay.kinetic hG h.smooth h.nonneg h.jet
  have hu := ims (by positivity) (matrixKinetic G hG).symm he d.p.as_weight d.p.contract (d.b.cut u)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  rw [← mul_assoc,show s^2*(4*(6*d.k^2)) = 24*(d.k*s)^2 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg d.pos hs.le) d.scale 2) (by norm_num)) (d.annulus u hs)
    (sq_nonneg _) (by positivity)

end Gate
end Critical.Shield.Rings


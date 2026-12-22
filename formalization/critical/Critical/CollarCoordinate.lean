import Critical.CollarDirection

/-! The affine Gaussian line has precisely the displaced pencil
used in the analytic estimate. The sign of the damping and the
power of the radius in the Cameron–Martin direction are explicit. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ContinuousMap
open LocalAverage
namespace Response
variable {φ : UnitTorusMollifier} {ε r w : ℝ} {z : UnitTorus}
  {hε : 0 < ε} (d : Response φ hε z r w)

theorem product :
    d.P.adjoint*d.P = torusMultiplication (complexify d.d) := by
  rw [d.self]
  refine ContinuousLinearMap.ext fun u => ?_
  apply Lp.ext
  filter_upwards [torusMultiplication_coe d.root u,torusMultiplication_coe d.root (d.P u),
    torusMultiplication_coe (complexify d.d) u] with x he hf hg
  change torusMultiplication d.root (d.P u) x = _
  rw [hf,hg]
  change d.root x*torusMultiplication d.root u x = _
  rw [he,← mul_assoc,← sq]
  change (Real.sqrt (d.d x):ℂ)^2 * _ = (d.d x:ℂ)*_
  rw [← Complex.ofReal_pow,Real.sq_sqrt (d.interval x).1]

theorem profile_eq : φ.coordinateProfile hε (direction z r w) =
    ((w⁻¹^2:ℝ):ℂ) • complexify d.d := by
  ext x
  rw [d.profile,ContinuousMap.smul_apply,Complex.ofReal_mul]
  rfl

theorem displaced (g : ℝ) (x : ℂ) :
    shift d.P (g/w^2) x =
      -torusScaledNoiseOperator (g:ℂ) (x • φ.coordinateProfile hε (direction z r w)) := by
  rw [shift,product,d.profile_eq,torusScaledNoiseOperator,map_smul,map_smul,smul_smul,
    smul_smul,neg_smul]
  have he : x*((g/w^2:ℝ):ℂ) = (g:ℂ)*x*((w⁻¹^2:ℝ):ℂ) := by
    push_cast
    rw [inv_pow]
    ring
  rw [he]
  rfl

theorem equation {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z)
    (g σ x : ℝ) (u : UnitTorusDomain) :
    pencil b ω d.P (g/w^2) σ x u =
      base b ω σ u - torusScaledNoiseOperator (g:ℂ)
        ((x:ℂ) • φ.coordinateProfile hε (direction z r w)) (u:UnitTorusL2) := by
  rw [pencil,d.displaced,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    Submodule.subtype_apply,ContinuousLinearMap.neg_apply,sub_eq_add_neg]

end Response
end Critical.Collar

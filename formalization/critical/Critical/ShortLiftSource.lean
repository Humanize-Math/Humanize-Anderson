import Critical.ShortProbeBundle
import Critical.ContactBridgePair

/-! The lifted test is the actual screened inverse applied to the
row of the screening correction at the origin. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Trajectory.FirstContact Decay RealAxis.HeatSymbol
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

theorem corr_coeff {G : KineticMatrix} (hG : matrixCube G (1/8)) {τ : ℝ} (hτ : 0 < τ)
    (j : Grid 4) :
    (torusOperatorFourierBasis 1).repr (Contact.corrVector hG hτ 0) j =
      (correctionSymbol τ (matrixSymbol G j) : ℂ) := by
  let e := torusOperatorFourierBasis 1
  let c : ℂ := correctionSymbol τ (matrixSymbol G j)
  have he : Screen.corr (matrixHeat G hG) τ (e j) = c • e j := by
    apply e.repr.injective
    ext k
    rw [Screen.corr_repr _ hτ,map_smul]
    change (correctionSymbol τ (matrixSymbol G k) : ℂ) * e.repr (e j) k = c * e.repr (e j) k
    by_cases hkj : k = j
    · rw [hkj]
    rw [show e.repr (e j) k = 0 from by
        rw [HilbertBasis.repr_apply_apply]; exact e.orthonormal.inner_eq_zero hkj,
      mul_zero,mul_zero]
  have ha : (fun x => ⟪Contact.corrVector hG hτ x,e j⟫_ℂ) =ᵐ[μ₀]
      fun x => c * torusOperatorModeFn 1 j x := by
    refine (Contact.corrVector_inner hG hτ _).trans ?_
    have hj : ⇑(e j) =ᵐ[μ₀] torusOperatorModeFn 1 j := by
      rw [show e j = torusOperatorMode 1 j from torusOperatorFourierBasis_apply j]
      exact torusOperatorMode_coe j
    rw [he]
    filter_upwards [Lp.coeFn_smul c (e j),hj] with x hx h'
    rw [hx,Pi.smul_apply,smul_eq_mul,h']
  have hh := congrFun (Measure.eq_of_ae_eq ha
    ((Contact.corrVector_continuous hG hτ).inner continuous_const)
    (continuous_const.mul (show Continuous (torusOperatorModeFn 1 j) from by
      unfold torusOperatorModeFn; fun_prop))) 0
  rw [HilbertBasis.repr_apply_apply,← inner_conj_symm,hh,
    show torusOperatorModeFn 1 j 0 = 1 from by simp [torusOperatorModeFn],mul_one]
  exact Complex.conj_ofReal _

def liftSource (hw : 0 < w) (z : Record.Box) :=
  ((w^2*Real.exp (w^2) : ℝ):ℂ) • Contact.corrVector z.cube (sq_pos_of_pos hw) 0

include hw in
theorem lift_source (h₁ : w ≤ 1) :
    (a z).screened (-Real.log w) (a z).D ⟨ψ hw h₁ z,ψ_domain hw h₁ z⟩ =
      liftSource hw z := by
  have he : (a z).shortGreen (-Real.log w) (liftSource hw z) = ψ hw h₁ z := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [shortGreen,torusFourierMultiplier_repr,time_eq hw,liftSource,map_smul,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,corr_coeff,ψ_repr,← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    let x := matrixSymbol z.matrix k
    have hx : 0 < x := (a z).pos k
    change cutoffGreenSymbol (w^2) x *(w^2*Real.exp (w^2)*correctionSymbol (w^2) x) =
      w^2*Real.exp (-(w^2*(x-1)))
    rw [mul_left_comm,cutoffGreenSymbol_mul_correctionSymbol (sq_pos_of_pos hw) hx,
      freeHeatSymbol,mul_assoc,← Real.exp_add]
    ring_nf
  exact congrArg ((a z).screened (-Real.log w) (a z).D)
    (show (⟨ψ hw h₁ z,ψ_domain hw h₁ z⟩:UnitTorusDomain) =
      ⟨_,(green_inverse z (-Real.log w)).inDomain (liftSource hw z)⟩ from
      Subtype.ext he.symm) |>.trans ((green_inverse z (-Real.log w)).apply_inverse _)

end Probe
end Critical.ShortTest.ShortAt

import PaperAlignment.CommonPhiBornExposure
import PaperAlignment.CommonPhiInitialIntegral
import Critical.ContactFourier

noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ContinuousMap
local instance commonPhiBornZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
namespace Exposure
variable {Z : Type} [MeasurableSpace Z] {s δ : ℝ} {M D : KineticMatrix}
  {hD : matrixCube D (1/8)} (p : Exposure Z hD s δ) (hM : matrixCube M (1/8))

open PhiPlane.Micro
local notation "f₀" => torusOperatorMode 1 (0:Grid 4)

theorem contact_mode (y : Contact Z δ) (hy : y.a.ω 0 = 1) (z : Z) :
    driftRate y.S (y.G z) = readMode (y.field z) := by
  let c := cutoffGreenSymbol y.S 1
  let K := y.a.shortGreen y.s
  have hc : 0 < c := cutoffGreenSymbol_pos y.positive zero_lt_one
  have hk : K f₀ = (c:ℂ) • f₀ := by unfold K; rw [shortGreen_mode,hy];rfl
  have hh : readMode K = c := by
    change (⟪f₀,K f₀⟫_ℂ).re = _
    rw [hk,inner_smul_right,inner_self_eq_norm_sq_to_K,
      (torusOperatorMode_orthonormal 1).norm_eq_one]
    simp
  have he : y.G z - K = K * y.field z * K :=
    Contact.screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  change (readMode (y.G z) - c)/c^2 = _
  rw [div_eq_iff (pow_ne_zero 2 hc.ne'),←hh,←map_sub,he,hh]
  change (⟪f₀,(K * y.field z * K) f₀⟫_ℂ).re = (⟪f₀,y.field z f₀⟫_ℂ).re * c^2
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hk,map_smul,
    show ∀ v, ⟪f₀,K v⟫_ℂ = ⟪K f₀,v⟫_ℂ from fun _ => (sym_short _ _ _ _).symm,
    hk,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem adjusted_readout (hp : p.bare.ref.D = (matrixKinetic M hM).D) (z : Z) :
    driftRate (time s) (p.resolved z) = readMode ((p.physicalContact hM hp).field z) := by
  rw [←p.contact_inverse hM hp z]
  refine contact_mode (p.physicalContact hM hp) ?_ z
  change (matrixHeat M hM).ω 0 = 1
  simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]

end Exposure
end Critical.Shield.Prescribed

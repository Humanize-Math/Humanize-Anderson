import PaperAlignment.CommonPhiMicroEnergy
import PaperAlignment.CommonPhiMicroSecond

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroEvaluateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {G H : KineticMatrix} {hH : matrixCube H (1/8)} {s : ℝ} {Z : Type}
  [MeasurableSpace Z] (p : Exposure Z hH s δ) (z : Z)
local notation "α₀" => matrixHeat H hH
local notation "f₀" => Mass.unitVector
local notation "c₀" => cutoffGreenSymbol (time s) 1

theorem channel_re (U : UnitTorusOperator) :
    (⟪f₀,U f₀⟫_ℂ).re = (channel 0 0 U).re := rfl

theorem second_apply (hG : matrixCube G (1/8))
    (hD : p.bare.ref.D = (matrixKinetic G hG).D) :
    δ*(channel 0 0 (p.resolved z * p.resolved z)).re ≤
      δ*(c₀)^2 + (time s+2*δ*(c₀))*((channel 0 0 (p.resolved z)).re-(c₀)) +
        time s*(c₀)^2*(channel 0 0 (p.bare.V z)).re := by
  let u := p.liftR z f₀
  have he : (channel 0 0 (p.resolved z * p.resolved z)).re = ‖(u:UnitTorusL2)‖^2 := by
    change (⟪f₀,p.resolved z (p.resolved z f₀)⟫_ℂ).re = ‖p.resolved z f₀‖^2
    rw [←sym_screen _ _ _ _ p.inverse z]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (p.resolved z f₀)).symm
  have hu : (α₀).screened s (p.bare.A z) u = f₀ := (p.inverse z).apply_inverse _
  rw [he,← unit_price (p.bare.V z)]
  have hy := (screen_gap p z).second (u:=u) (e:=f₀) (x:=constantTest (time s))
    (W:=p.bare.V z) (c:=(c₀)) hu (constant_coe (time s)) unit_norm (constant_test p z hG hD)
  exact hy

theorem jump_apply (hG : matrixCube G (1/8))
    (hD : p.bare.ref.D = (matrixKinetic G hG).D)
    (b : Exposure Z hH s δ) {M : ℝ} (hm : 0 ≤ M) (hp : Added P (time s) M)
    (hV : b.bare.V z = p.bare.V z + P) (hD' : b.bare.ref.D = p.bare.ref.D) :
    δ*(c₀)^2*(channel 0 0 (b.bare.V z)).re ≤
      (δ+4*M)*(c₀)^2*(channel 0 0 (p.bare.V z)).re +
      (2*δ+8*M)*((channel 0 0 (p.resolved z)).re-(c₀)) -
      (2*δ+4*M)*((channel 0 0 (b.resolved z)).re-(c₀)) := by
  let u := p.liftR z f₀
  let v := b.liftR z f₀
  have hu : (α₀).screened s (p.bare.A z) u = f₀ := (p.inverse z).apply_inverse _
  have hv : (α₀).screened s (p.bare.A z) v + P (v:UnitTorusL2) = f₀ := by
    have hh : (α₀).screened s (b.bare.A z) v = f₀ := (b.inverse z).apply_inverse _
    rw [screened_apply,Sample.apply,hV,hD',ContinuousLinearMap.add_apply] at hh
    rw [screened_apply,Sample.apply]
    refine Eq.trans ?_ hh
    abel
  rw [hV,←unit_price (p.bare.V z + P),←unit_price (p.bare.V z)]
  have hy := (screen_gap p z).step (e:=f₀) (u:=u) (v:=v) (P:=P) (W:=p.bare.V z)
    (x:=constantTest (time s)) (c:=(c₀)) (M:=M) p.pos hm hp hu hv (constant_coe (time s))
    unit_norm (constant_test p z hG hD)
  exact hy

end Micro
end PhiPlane
end Critical.Shield.Prescribed

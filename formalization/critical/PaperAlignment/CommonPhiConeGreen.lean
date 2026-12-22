import PaperAlignment.CommonPhiConeSlope
import Critical.AlarmShell

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeGreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}


open Decay
variable {B : ℝ}

private theorem guard_cone {A β U : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hβ : 0 < β)
    (hu : 0 ≤ U) : ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min β 1 ∧ (A*κ)^2*U ≤ δ/2 := by
  let c := min β 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*U+1)))
  let κ := min c d
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min hc hs
  have he : κ*(4*A+1) ≤ min β 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left c d)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c d) 2
  rw [show d^2 = δ/(2*(A^2*U+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩
/-- The physical matrix and the screening reference are independent. -/
theorem cone_green (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {Z : Type} [MeasurableSpace Z] (s : Sample Z) (z : Z)
        {G H : KineticMatrix} (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8)),
        s.ref.D = (matrixKinetic G hG).D → Decay.Prepared (s.V z) w B →
        let a := matrixHeat H hH
        Screen.Lower a (Screen.form (s.A z)) (w^2) δ →
        ∀ {R : UnitTorusOperator}, IsDomainInverse (Local.op a (s.A z) (w^2)) R →
          Weighted R κ w (2/δ*w^2) := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := guard_cone hd hA hb (by positivity : 0 ≤ 6+B+M)
  refine ⟨κ,hκ,?_⟩
  intro w hw hu hπ Z _ s z G H hG hH href hv a hgap R hi
  let k := A*κ/w
  let ψ := Decay.radial 0 w κ
  have hψ : Decay.Gauge ψ k := hg 0 hw hκ.le
  have hh : 4*k*w ≤ min b 1 := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := Decay.kinetic hG hψ.smooth hψ.nonneg hψ.jet
  rw [← href] at hid
  have hc : Decay.Error (s.A z) ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) (s.symm z) (s.apply z)
  have hs (x y : UnitTorusL2) :
      ⟪Screen.corr a (w^2) x,y⟫_ℂ = ⟪x,Screen.corr a (w^2) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,LocalAverage.corr_self]
  have h := hc.add (he hH hw hu hπ hψ (hh.trans (min_le_left _ _))) hs
    (Local.op_apply a (s.A z) (w^2))
  have herr : Decay.Error (Local.op a (s.A z) (w^2)) ψ (δ/2/w^2) := by
    apply h.mono
    rw [show 6*k^2+k^2*B+k^2*M = ((A*κ)^2*(6+B+M))/w^2 by unfold k; ring]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  have hc' (v : UnitTorusDomain) : δ/w^2 * ‖(v:UnitTorusL2)‖^2 ≤
      (⟪Local.op a (s.A z) (w^2) v,(v:UnitTorusL2)⟫_ℂ).re := by
    have hc := hgap v
    rw [Screen.mass,Screen.level,Screen.form] at hc
    rw [Local.op_apply,inner_add_left,Complex.add_re]
    linarith only [hc]
  have hv (u : UnitTorusL2) := Decay.weighted hi hc'
    (div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hw)) hψ.smooth herr u
  rw [show (δ/w^2-δ/2/w^2)⁻¹ = 2/δ*w^2 by
    rw [← sub_div,show δ-δ/2 = δ/2 by ring,inv_div]; ring] at hv
  exact hv

end PhiPlane
end Critical.Shield.Prescribed

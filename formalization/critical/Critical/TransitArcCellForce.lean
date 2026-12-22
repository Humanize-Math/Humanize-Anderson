import Critical.TransitArcCellChord
import Critical.TransitArcCellRapid
import Critical.SeedPrincipal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcCellForceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

open Shield.VaryMatrix
variable {e : Modes.Sample Ω} {r h J C B : ℝ} {F : ℝ}

def responseState (he : Secure e t a M) (z : Ω) (f : E₀) : UnitTorusDomain :=
  ⟨reaction e t a z f,(he.solve z).1.inDomain f⟩

def sourceChange (he : Secure e t a M) (d : Modes.Sample Ω) (z : Ω) (r : ℝ) (f : E₀) :=
  (r:ℂ) • (f - addBounded (d.A z) (screen t a) (responseState he z f))

theorem sourceChange_eq {M' : ℝ} (hd : Secure d t a M') (he : Secure e t a M)
    (z : Ω) (r : ℝ) (f : E₀) :
    (r:ℂ) • (reaction d t a z f - reaction e t a z f) =
    reaction d t a z (sourceChange he d z r f) := by
  rw [sourceChange,map_smul,map_sub,(hd.solve z).1.inverse_apply]
  rfl

theorem sourceChange_estimate (he : Secure e t a M)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hb : ∀ z, ‖e.V z‖ ≤ J) (hv : ∀ z, ‖d.V z-e.V z‖ ≤ C)
    (hG : Modes.matrixCube G (1/8)) (hH : Modes.matrixCube G' (1/8))
    (hD : d.ref.D = (Modes.matrixKinetic G hG).D)
    (hE : e.ref.D = (Modes.matrixKinetic G' hH).D)
    (hm : ∀ i j, |G i j - G' i j| ≤ F) (z : Ω) (r : ℝ) (f : E₀) :
    ‖sourceChange he d z r f‖ ≤ |r| * (8*F*(1+J*M)+C*M)*‖f‖ := by
  have hM := he.amount
  let S := reaction e t a z
  let L := screen t a
  let v : UnitTorusDomain := ⟨S f,(he.solve z).1.inDomain f⟩
  let y := Modes.matrixHeat _ (Trajectory.Body.cube (0,0,a) he.small)
  let p := -Real.log (Real.sqrt t)
  have heq : L = y.L p := screen_eq he.positive he.small
  have H₀ : e.ref.D v + (e.V z (S f) + L (S f)) = f := by
    rw [← add_assoc]
    exact (he.solve z).1.apply_inverse f
  have hS : ‖S f‖ ≤ M*‖f‖ := (S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (he.solve z).2 (norm_nonneg _))
  have hs₁ : y.screened p (Modes.matrixKinetic G' hH).D v = f - e.V z (S f) := by
    rw [RealAxis.HeatSymbol.screened_apply,← hE,← heq]
    apply eq_sub_of_add_eq
    rw [add_right_comm,add_assoc]
    exact H₀
  have hs₂ : ‖y.screened p (Modes.matrixKinetic G' hH).D v‖ ≤ (1+J*M)*‖f‖ := by
    rw [hs₁,add_mul,one_mul,mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (((e.V z).le_opNorm _).trans
      (mul_le_mul (hb z) hS (norm_nonneg _) hJ)))
  let w := addBounded (d.A z) L v - f
  have hw : w = (y.screened p (Modes.matrixKinetic G hG).D v -
      y.screened p (Modes.matrixKinetic G' hH).D v) + (d.V z - e.V z) (S f) := by
    rw [hs₁,RealAxis.HeatSymbol.screened_apply,← heq,← hD,ContinuousLinearMap.sub_apply]
    change d.ref.D v + d.V z (S f) + L (S f) - f =
      d.ref.D v + L (S f) - (f-e.V z (S f)) + (d.V z (S f)-e.V z (S f))
    abel
  have hw' : ‖w‖ ≤ (8*F*(1+J*M)+C*M)*‖f‖ := by
    rw [hw]
    exact (norm_add_le _ _).trans ((add_le_add
      ((screened_change hG hH hF hm p (Or.inl (rfl : y = y)) v).trans
        (mul_le_mul_of_nonneg_left hs₂ (by positivity)))
      (((d.V z-e.V z).le_opNorm _).trans (mul_le_mul (hv z) hS (norm_nonneg _) hC))).trans_eq
      (by ring))
  rw [sourceChange,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw' (abs_nonneg _)

theorem sourceChange_price (he : Secure e t a (t/(1/4))) (hr : r ≠ 0) (hB : 0 ≤ B)
    (hb : ∀ z, t*‖e.V z‖ ≤ 1/8) (hv : ∀ z, t*(|r| * ‖d.V z-e.V z‖) ≤ B)
    (hG : Modes.matrixCube G (1/8)) (hH : Modes.matrixCube G' (1/8))
    (hD : d.ref.D = (Modes.matrixKinetic G hG).D)
    (hE : e.ref.D = (Modes.matrixKinetic G' hH).D)
    (hm : ∀ i j, |r| * |G i j - G' i j| ≤ 2) (z : Ω) (f : E₀) :
    ‖sourceChange he d z r f‖ ≤ (24+4*B)*‖f‖ := by
  have ht := he.positive
  have hp := abs_pos.mpr hr
  have h₀ (z : Ω) : ‖e.V z‖ ≤ (1/8)/t :=
    (le_div_iff₀ ht).mpr (by rw [mul_comm];exact hb z)
  have h₁ (z : Ω) : ‖d.V z - e.V z‖ ≤ B/t/|r| := by
    rw [le_div_iff₀ hp,mul_comm,le_div_iff₀ ht,mul_comm];exact hv z
  have h₂ (i j) : |G i j - G' i j| ≤ 2/|r| :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hm _ _)
  exact (sourceChange_estimate he (by positivity : 0 ≤ (1/8)/t)
    (by positivity : 0 ≤ B/t/|r|) (by positivity : 0 ≤ 2/|r|)
      h₀ h₁ hG hH hD hE h₂ z r f).trans_eq (by field_simp; ring)

end Critical.LinearFlow.Meter

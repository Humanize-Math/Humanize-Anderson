import Critical.TransitArcCellShift
import Critical.RadialComparison

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayTiltInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayTiltSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


private theorem diagonal_sum {u v : UnitTorusL2} {b : Grid 4 → ℝ}
    (hv : ∀ k, (torusOperatorFourierBasis 1).repr v k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) :
    HasSum (fun k : Grid 4 => b k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪v,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e v k,e u k⟫_ℂ)
      ⟪e v,e u⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map v u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e v k,e u k⟫_ℂ).re
  rw [show e v k = (b k : ℂ) • e u k from hv k,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))



private theorem tilt_lower (hG : matrixCube G (1/8)) (hp : matrixCube (blend G G' (h*r)) (1/8))
    (hf : ∀ i j, |r| * |G' i j-G i j| ≤ 2) (hh : 0 < h) (u : UnitTorusDomain) :
    (1-16*h)*(⟪(matrixKinetic G hG).D u,(u:E₀)⟫_ℂ).re ≤
      (⟪(matrixKinetic _ hp).D u,(u:E₀)⟫_ℂ).re := by
  have he (i j) : |blend G G' (h*r) i j - G i j| ≤ h*2 := by
    simp only [blend,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
      add_sub_cancel_left,abs_mul,abs_of_pos hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf i j) hh.le
  refine hasSum_le (fun k => ?_) ((diagonal_sum (matrixKinetic_repr hG u)).mul_left (1-16*h))
    (diagonal_sum (matrixKinetic_repr hp u))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hb := (matrixHeat G hG).lower k
  change 1 + frequency k ≤ 2*matrixSymbol G k at hb
  linarith only [hh,mul_le_mul_of_nonneg_left hb hh.le,
    (abs_le.mp (matrixSymbol_change (by positivity) he k)).1]

private theorem tilt_account {D V Y S X T : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hd : 0 < δ)
    (hp : 0 < h) (hw : h ≤ 1/64) (hc : h*(16*J+B) ≤ δ/4)
    (hx : 0 ≤ X) (hs : 0 ≤ S) (hg : X ≤ t/δ*(D+V+S)) (hv : -J*X ≤ V)
    (hk : (1-16*h)*D ≤ T) (hy : -(h*B)*X ≤ Y-V) :
    X ≤ t/(δ/2)*(T+Y+S) := by
  rw [← inv_div,le_inv_mul_iff₀ (by positivity : 0 < δ/t)] at hg
  rw [← inv_div,le_inv_mul_iff₀ (by positivity : 0 < δ/2/t)]
  have he : δ/4 ≤ (δ/t)/4 := by
    exact div_le_div_of_nonneg_right (le_div_self hd.le ht hu) (by norm_num)
  rw [show δ/2/t = (δ/t)/2 by ring]
  linarith only [hk,hy,mul_le_mul_of_nonneg_left hv (show 0 ≤ 16*h by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-16*h by linarith only [hw]),
    mul_le_mul_of_nonneg_right (by linarith only [hw] : 3/4 ≤ 1-16*h)
      (mul_nonneg (div_nonneg hd.le ht.le) hx),mul_le_mul_of_nonneg_right (hc.trans he) hx,
    mul_nonneg hp.le hs]

theorem secure_combined (hd : Secure d t a (t/δ)) (hu : t ≤ 1) (hδ : 0 < δ)
    (hG : matrixCube G (1/8)) (hd' : d.ref.D = (matrixKinetic _ hG).D)
    (hf : ∀ i j, |r| * |G' i j-G i j| ≤ 2)
    (hV : ∀ z, ‖d.V z‖ ≤ J) (hv : ∀ z, |r| * ‖e.V z-d.V z‖ ≤ B)
    (hh : 0 < h) (hw : h ≤ 1/64) (hc : h*(16*J+B) ≤ δ/4)
    (hp : matrixCube (blend G G' (h*r)) (1/8)) :
    Secure (combined d e (h*r) hp) t a (t/(δ/2)) := by
  have ht := hd.positive
  refine ⟨ht,hd.small,by positivity,?_⟩
  intro z u
  have hg := hd.gap z u
  have hs : 0 ≤ (⟪screen t a (u:E₀),(u:E₀)⟫_ℂ).re := by
    rw [screen_eq ht hd.small]
    exact Screen.corr_pos _ ht _
  let Y := (combined d e (h*r) hp).V z
  have hy : ‖Y - d.V z‖ ≤ h*B := by
    unfold Y combined
    dsimp only
    rw [add_sub_cancel_left]
    refine (norm_smul_le ((h*r:ℝ):ℂ) (e.V z-d.V z)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv _) hh.le
  have hv₁ := (abs_le.mp ((Shield.Local.quad_bound (d.V z) (u:E₀)).trans
    (mul_le_mul_of_nonneg_right (hV z) (sq_nonneg _)))).1
  have hv₂ := (abs_le.mp ((Shield.Local.quad_bound (Y-d.V z) (u:E₀)).trans
    (mul_le_mul_of_nonneg_right hy (sq_nonneg _)))).1
  rw [Shield.Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,← neg_mul] at hv₂
  rw [Shield.Local.quad,← neg_mul] at hv₁
  change _ ≤ _*(⟪d.ref.D u + d.V z (u:E₀) + screen t a (u:E₀),(u:E₀)⟫_ℂ).re at hg
  change _ ≤ _*(⟪(matrixKinetic _ hp).D u + Y (u:E₀) + screen t a (u:E₀),(u:E₀)⟫_ℂ).re
  rw [hd'] at hg
  simp only [inner_add_left,Complex.add_re] at hg ⊢
  exact tilt_account ht hu hδ hh hw hc (sq_nonneg _) hs hg hv₁ (tilt_lower hG hp hf hh u) hv₂

end Critical.LinearFlow.Meter

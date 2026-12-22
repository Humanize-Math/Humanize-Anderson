import Critical.RadialSymbols
import Critical.RadialRelative

/-! A common local domination coefficient, depending on the
reference gap, converts perturbations of the principal matrix
and the bounded potential into relative perturbations of forms. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


variable {t δ ε M : ℝ} {G H : KineticMatrix}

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


def kinetic (hG : matrixCube G (1/8)) (t : ℝ) (u : UnitTorusDomain) :=
  (⟪(matrixKinetic G hG).D u,(u:UnitTorusL2)⟫_ℂ).re +
    (⟪Screen.corr (matrixHeat G hG) t (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re

theorem kinetic_sum (hG : matrixCube G (1/8)) (ht : 0 < t) (u : UnitTorusDomain) :
    HasSum (fun k : Grid 4 => (matrixSymbol G k + correctionSymbol t (matrixSymbol G k)) *
      ‖(torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k‖^2) (kinetic hG t u) := by
  simp_rw [add_mul]
  exact (diagonal_sum (matrixKinetic_repr hG u)).add
    (Screen.corr_sum (matrixHeat G hG) ht (u:UnitTorusL2))

theorem kinetic_change (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (u : UnitTorusDomain) :
    kinetic hG t u ≤ (1+8*ε)*kinetic hH t u := by
  refine hasSum_le (fun k => ?_) (kinetic_sum hG ht u)
    ((kinetic_sum hH ht u).mul_left (1+8*ε))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (symbol_le hG hH ht he h k) (sq_nonneg _)

variable {Z : Type} [MeasurableSpace Z] {b c : Sample Z}

theorem split (z : Z) (hG : matrixCube G (1/8)) (hb : b.ref.D = (matrixKinetic G hG).D)
    (t : ℝ) (u : UnitTorusDomain) :
    Screen.level (matrixHeat G hG) (Screen.form (b.A z)) t u =
      kinetic hG t u + Local.quad (b.V z) (u:UnitTorusL2) := by
  rw [Screen.level,Screen.form,b.apply,hb,inner_add_left,Complex.add_re,kinetic,Local.quad]
  ring

def budget (t δ M : ℝ) := 8+(1+8*M)*(t/δ)

theorem compare (ht : 0 < t) (hd : 0 < δ)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hb : b.ref.D = (matrixKinetic G hG).D) (hc : c.ref.D = (matrixKinetic H hH).D)
    {z : Z} (hl : Screen.Lower (matrixHeat H hH) (Screen.form (c.A z)) t δ)
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (hv : ‖b.V z - c.V z‖ ≤ ε) (hu : ‖c.V z‖ ≤ M) :
    Above (matrixHeat G hG) (b.A z) (matrixHeat H hH) (c.A z) t (ε*budget t δ M) := by
  intro u
  have hg := hl u
  rw [Screen.mass,split z hH hc] at hg
  have hm : ‖(u:UnitTorusL2)‖^2 ≤
      t/δ*(kinetic hH t u + Local.quad (c.V z) (u:UnitTorusL2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ t/δ))
    exact le_of_eq (by field_simp; ring)
  have hc' := (abs_le.mp ((Local.quad_bound (c.V z) (u:UnitTorusL2)).trans
    (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))).1
  have hv' := (abs_le.mp ((Local.quad_bound (b.V z-c.V z) (u:UnitTorusL2)).trans
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))).2
  rw [show Local.quad (b.V z-c.V z) (u:UnitTorusL2) = Local.quad (b.V z) (u:UnitTorusL2)
    - Local.quad (c.V z) (u:UnitTorusL2) by
      simp only [Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]] at hv'
  have := (norm_nonneg _).trans hu
  rw [split z hG hb,split z hH hc,budget]
  linarith only [kinetic_change hG hH ht he h u,hv',
    mul_le_mul_of_nonneg_left hc' he,
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε*(1+8*M))]


end Critical.Shield.VaryMatrix

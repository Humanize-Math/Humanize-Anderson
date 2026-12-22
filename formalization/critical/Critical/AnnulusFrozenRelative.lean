import Critical.AnnulusFrozenSymbol
import Critical.RadialComparison

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenRelativeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

open VaryMatrix
variable {M : ℝ} {G H : KineticMatrix}
def diagonal (hd : 0 < δ) (hu : δ ≤ 1/8) (hG : matrixCube G (1/8))
    (t : ℝ) (u : UnitTorusDomain) :=
  (⟪(matrixKinetic G hG).D u,(u:UnitTorusL2)⟫_ℂ).re +
    (⟪Screen.corr (pick hd hu (matrixHeat G hG)) t (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re

theorem diagonal_sum (hd : 0 < δ) (hu : δ ≤ 1/8) (hG : matrixCube G (1/8))
    (ht : 0 < t) (u : UnitTorusDomain) :
    HasSum (fun k : Grid 4 => energy hd hu (matrixHeat G hG) t k *
      ‖(torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k‖^2) (diagonal hd hu hG t u) := by
  let a := matrixHeat G hG
  have hh := ((kinetic_sum hG ht u).sub (Screen.corr_sum a ht (u:UnitTorusL2))).add
    (Screen.corr_sum (pick hd hu a) ht (u:UnitTorusL2))
  simpa only [energy,diagonal,VaryMatrix.kinetic,add_mul,a,matrixHeat,add_sub_cancel_right] using hh

theorem diagonal_change (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ k, |matrixSymbol G k - matrixSymbol H k| +
        |(pick hd hu (matrixHeat G hG)).ω k - (pick hd hu (matrixHeat H hH)).ω k| ≤
          4*ε*frequency k) (u : UnitTorusDomain) :
    diagonal hd hu hG t u ≤ (1+8*ε)*diagonal hd hu hH t u := by
  refine hasSum_le (fun k => ?_) (diagonal_sum hd hu hG ht u)
    ((diagonal_sum hd hu hH ht u).mul_left (1+8*ε))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (symbol_le hd hu hG hH ht he h k) (sq_nonneg _)

variable {b c : Sample Z}

theorem tracked_split (hd : 0 < δ) (hu : δ ≤ 1/8) (z : Z)
    (hG : matrixCube G (1/8)) (hb : b.ref.D = (matrixKinetic G hG).D)
    (t : ℝ) (u : UnitTorusDomain) :
    Screen.level (pick hd hu (matrixHeat G hG)) (Screen.form (b.A z)) t u =
      diagonal hd hu hG t u + Local.quad (b.V z) (u:UnitTorusL2) := by
  rw [Screen.level,Screen.form,b.apply,hb,inner_add_left,Complex.add_re,diagonal,Local.quad]
  ring

theorem compare_of_relative (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hb : b.ref.D = (matrixKinetic G hG).D) (hc : c.ref.D = (matrixKinetic H hH).D)
    {z : Z} (hl : Screen.Lower (matrixHeat H hH) (Screen.form (c.A z)) t δ)
    (he : 0 ≤ ε) (h : ∀ k, |matrixSymbol G k - matrixSymbol H k| +
        |(pick hd hu (matrixHeat G hG)).ω k - (pick hd hu (matrixHeat H hH)).ω k| ≤
          4*ε*frequency k)
    (hv : ‖b.V z - c.V z‖ ≤ ε) (hM : ‖c.V z‖ ≤ M) :
    VaryMatrix.Above (pick hd hu (matrixHeat G hG)) (b.A z) (pick hd hu (matrixHeat H hH)) (c.A z) t (ε*budget t δ M) := by
  intro u
  have hg := ((above hd hu _).lower ht hl) u
  rw [Screen.mass,tracked_split hd hu z hH hc] at hg
  have hm : ‖(u:UnitTorusL2)‖^2 ≤
      t/δ*(diagonal hd hu hH t u + Local.quad (c.V z) (u:UnitTorusL2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ t/δ))
    exact le_of_eq (by field_simp; ring)
  have hc' := (abs_le.mp ((Local.quad_bound (c.V z) (u:UnitTorusL2)).trans
    (mul_le_mul_of_nonneg_right hM (sq_nonneg _)))).1
  have hv' := (abs_le.mp ((Local.quad_bound (b.V z-c.V z) (u:UnitTorusL2)).trans
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))).2
  rw [show Local.quad (b.V z-c.V z) (u:UnitTorusL2) = Local.quad (b.V z) (u:UnitTorusL2)
    - Local.quad (c.V z) (u:UnitTorusL2) by
      simp only [Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]] at hv'
  have := (norm_nonneg _).trans hM
  rw [tracked_split hd hu z hG hb,tracked_split hd hu z hH hc,budget]
  linarith only [diagonal_change hd hu hG hH ht he h u,hv',
    mul_le_mul_of_nonneg_left hc' he,
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε*(1+8*M))]

theorem compare_fixed (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hb : b.ref.D = (matrixKinetic G hG).D) (hc : c.ref.D = (matrixKinetic H hH).D)
    {z : Z} (hl : Screen.Lower (matrixHeat H hH) (Screen.form (c.A z)) t δ)
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (heq : pick hd hu (matrixHeat G hG) = pick hd hu (matrixHeat H hH))
    (hv : ‖b.V z - c.V z‖ ≤ ε) (hM : ‖c.V z‖ ≤ M) :
    VaryMatrix.Above (pick hd hu (matrixHeat G hG)) (b.A z) (pick hd hu (matrixHeat H hH)) (c.A z) t (ε*budget t δ M) := by
  refine compare_of_relative hd hu ht hG hH hb hc hl he ?_ hv hM
  intro k
  rw [heq,sub_self,abs_zero,add_zero]
  exact matrixSymbol_change he h k

theorem compare (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hb : b.ref.D = (matrixKinetic G hG).D) (hc : c.ref.D = (matrixKinetic H hH).D)
    {z : Z} (hl : Screen.Lower (matrixHeat H hH) (Screen.form (c.A z)) t δ)
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (hv : ‖b.V z - c.V z‖ ≤ ε) (hM : ‖c.V z‖ ≤ M) :
    VaryMatrix.Above (pick hd hu (matrixHeat G hG)) (b.A z) (pick hd hu (matrixHeat H hH)) (c.A z) t (7*(ε*budget t δ M)) := by
  rw [← mul_assoc]
  refine compare_of_relative hd hu ht hG hH hb hc hl (by positivity) ?_
    (hv.trans (by linarith only [he])) hM
  intro k
  exact (add_le_add (matrixSymbol_change he h k) (Blend.change hd hu hG hH he h k)).trans_eq
    (by ring)

end Critical.Shield.Frozen


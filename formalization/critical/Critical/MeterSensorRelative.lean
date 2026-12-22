import Critical.AnnulusFrozenRelative

/-! Scale-dependent comparison with separate costs for the kinetic
matrix and the potential. The latter is multiplied by the heat time. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Frozen
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance meterSensorRelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000


variable {t δ ε M : ℝ} {G H : KineticMatrix}

variable {Z : Type} [MeasurableSpace Z] {b c : Sample Z}
theorem compare_selected {η : ℝ} (ht : 0 < t) (hd : 0 < δ) (hs : δ ≤ 1/8)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hb : b.ref.D = (matrixKinetic G hG).D) (hc : c.ref.D = (matrixKinetic H hH).D)
    {z : Z} (hl : Screen.Lower (matrixHeat H hH) (Screen.form (c.A z)) t δ)
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (eq : Frozen.pick hd hs (matrixHeat G hG) = Frozen.pick hd hs (matrixHeat H hH))
    (hv : ‖b.V z - c.V z‖ ≤ η) (hu : ‖c.V z‖ ≤ M)
    (hk : ε*M ≤ η) (ht' : ε ≤ η*(t/δ)) :
    VaryMatrix.Above (Frozen.pick hd hs (matrixHeat G hG)) (b.A z) (Frozen.pick hd hs (matrixHeat H hH)) (c.A z) t (17*η*(t/δ)) := by
  intro u
  have hg := (Frozen.above hd hs _).lower ht hl u
  rw [Screen.mass,tracked_split hd hs z hH hc] at hg
  have hm : ‖(u:UnitTorusL2)‖^2 ≤
      t/δ*(diagonal hd hs hH t u + Local.quad (c.V z) (u:UnitTorusL2)) := by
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
  have hh := (norm_nonneg _).trans hv
  have hn : 0 ≤ diagonal hd hs hH t u + Local.quad (c.V z) (u:UnitTorusL2) :=
    (mul_nonneg (div_nonneg hd.le ht.le) (sq_nonneg _)).trans hg
  rw [tracked_split hd hs z hG hb,tracked_split hd hs z hH hc]
  have hx : ∀ k, |matrixSymbol G k - matrixSymbol H k| +
        |(Frozen.pick hd hs (matrixHeat G hG)).ω k - (Frozen.pick hd hs (matrixHeat H hH)).ω k| ≤
          4*ε*frequency k := by
    intro k
    rw [eq,sub_self,abs_zero,add_zero]
    exact matrixSymbol_change he h k
  linarith only [diagonal_change hd hs hG hH ht he hx u,hv',
    mul_le_mul_of_nonneg_left hc' he,
    mul_le_mul_of_nonneg_right ht' hn,
    mul_le_mul_of_nonneg_right hk (sq_nonneg ‖(u:UnitTorusL2)‖),
    mul_le_mul_of_nonneg_left hm hh]


end Critical.Shield.VaryMatrix

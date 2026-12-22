import Critical.MeterOneStep

/-! Quadratic forms with one and the same arbitrary screen. A change
of the bare kinetic matrix is controlled without ordering the two
symbols or identifying the prescribed symbol with a selector. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance commonPrescribedRelativeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
variable {Z : Type} [MeasurableSpace Z] {t δ ε M : ℝ} {a : HeatSymbol}
open VaryMatrix
variable {G H : KineticMatrix}

def energy (a : HeatSymbol) (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  matrixSymbol G k + correctionSymbol t (a.ω k)

theorem symbol_le (a : HeatSymbol) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    energy a G t k ≤ (1+8*ε)*energy a H t k := by
  have hb := (abs_le.mp (hH.bound (by norm_num) k)).1
  change _ ≤ matrixSymbol H k - (1+frequency k) at hb
  have hi : frequency k ≤ 2*energy a H t k := by
    unfold energy
    linarith only [hb,correctionSymbol_pos ht (a.pos k)]
  have hh : energy a G t k - energy a H t k ≤ 4*ε*frequency k := by
    rw [energy,energy,add_sub_add_right_eq_sub]
    exact (le_abs_self _).trans (matrixSymbol_change he h k)
  linarith only [hh,mul_le_mul_of_nonneg_left hi he]

def diagonal (a : HeatSymbol) (hG : matrixCube G (1/8))
    (t : ℝ) (u : UnitTorusDomain) :=
  (⟪(matrixKinetic G hG).D u,(u:UnitTorusL2)⟫_ℂ).re +
    (⟪Screen.corr a t (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re

theorem diagonal_sum (a : HeatSymbol) (hG : matrixCube G (1/8))
    (ht : 0 < t) (u : UnitTorusDomain) :
    HasSum (fun k : Grid 4 => energy a G t k *
      ‖(torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k‖^2) (diagonal a hG t u) := by
  let g := matrixHeat G hG
  have hh := ((kinetic_sum hG ht u).sub (Screen.corr_sum g ht (u:UnitTorusL2))).add
    (Screen.corr_sum a ht (u:UnitTorusL2))
  simpa only [energy,diagonal,VaryMatrix.kinetic,add_mul,g,matrixHeat,add_sub_cancel_right] using hh

theorem diagonal_change (a : HeatSymbol)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (u : UnitTorusDomain) :
    diagonal a hG t u ≤ (1+8*ε)*diagonal a hH t u := by
  refine hasSum_le (fun k => ?_) (diagonal_sum a hG ht u)
    ((diagonal_sum a hH ht u).mul_left (1+8*ε))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (symbol_le a hH ht he h k) (sq_nonneg _)

variable {b c : Sample Z}

theorem tracked_split (a : HeatSymbol) (z : Z)
    (hG : matrixCube G (1/8)) (hb : b.ref.D = (matrixKinetic G hG).D)
    (t : ℝ) (u : UnitTorusDomain) :
    Screen.level a (Screen.form (b.A z)) t u =
      diagonal a hG t u + Local.quad (b.V z) (u:UnitTorusL2) := by
  rw [Screen.level,Screen.form,b.apply,hb,inner_add_left,Complex.add_re,diagonal,Local.quad]
  ring


theorem compare_scaled {η : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hb : b.ref.D = (matrixKinetic G hG).D) (hc : c.ref.D = (matrixKinetic H hH).D)
    {z : Z} (hl : Screen.Lower a (Screen.form (c.A z)) t δ)
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (hv : ‖b.V z - c.V z‖ ≤ η) (hu : ‖c.V z‖ ≤ M)
    (hk : ε*M ≤ η) (ht' : ε ≤ η*(t/δ)) :
    VaryMatrix.Above a (b.A z) a (c.A z) t (17*η*(t/δ)) := by
  intro u
  have hg := hl u
  rw [Screen.mass,tracked_split a z hH hc] at hg
  have hm : ‖(u:UnitTorusL2)‖^2 ≤
      t/δ*(diagonal a hH t u + Local.quad (c.V z) (u:UnitTorusL2)) := by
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
  have hn : 0 ≤ diagonal a hH t u + Local.quad (c.V z) (u:UnitTorusL2) :=
    (mul_nonneg (div_nonneg hd.le ht.le) (sq_nonneg _)).trans hg
  rw [tracked_split a z hG hb,tracked_split a z hH hc]
  linarith only [diagonal_change a hG hH ht he h u,hv',
    mul_le_mul_of_nonneg_left hc' he,
    mul_le_mul_of_nonneg_right ht' hn,
    mul_le_mul_of_nonneg_right hk (sq_nonneg ‖(u:UnitTorusL2)‖),
    mul_le_mul_of_nonneg_left hm hh]

#print axioms compare_scaled
end Critical.Shield.Prescribed

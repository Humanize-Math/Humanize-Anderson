import Critical.HeatLower

/-!
# A uniform quadratic lower bound for the cubic heat vector

The cube is specified by its Fourier convolution in the enlarged
coordinates. Absolute summability is proved before restricting the
convolution to the two finite boxes of low modes.
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

def ψCubeCoeff (w : ℝ) (z : Record.Box) (k : Grid 4) : ℝ :=
  w^4 * ∑' p : Grid 4 × Grid 4,
    ψCoeff w z p.1 * ψCoeff w z p.2 * ψCoeff w z (k-p.1-p.2)

theorem ψCubeCoeff_nonneg (w : ℝ) (z : Record.Box) (k : Grid 4) :
    0 ≤ ψCubeCoeff w z k :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => mul_nonneg
    (mul_nonneg (ψCoeff_nonneg _ _ _) (ψCoeff_nonneg _ _ _)) (ψCoeff_nonneg _ _ _))

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

include hw h₁ in
theorem ψCoeff_summable : Summable (ψCoeff w z) := by
  have hs : Summable (fun k => |heatProbe w z k|) := by
    simpa using heatProbe_summable_weighted hw h₁ z 0
  refine (hs.mul_left (2*(w^2)⁻¹)).of_nonneg_of_le (ψCoeff_nonneg _ _) fun k => ?_
  have hm : 1 ≤ 2 * matrixSymbol z.matrix k :=
    (massiveFrequency_ge 1 k).trans ((a z).lower k)
  have he : heatProbe w z k = w^2 * matrixSymbol z.matrix k * ψCoeff w z k := by
    unfold heatProbe ψCoeff
    ring
  rw [abs_of_nonneg (heatProbe_nonneg w z k),he,← mul_assoc]
  refine le_mul_of_one_le_left (ψCoeff_nonneg _ _ _) (hm.trans_eq ?_)
  field_simp
  ring

private def tripleIndex : (Grid 4 × (Grid 4 × Grid 4)) ≃ ((Grid 4 × Grid 4) × Grid 4) where
  toFun p := (p.2,p.1-p.2.1-p.2.2)
  invFun p := (p.2+p.1.2+p.1.1,p.1)
  left_inv p := by simp
  right_inv p := by simp

include hw h₁ in
theorem ψCube_sums :
    (∀ k : Grid 4, Summable (fun p : Grid 4 × Grid 4 =>
      ψCoeff w z p.1 * ψCoeff w z p.2 * ψCoeff w z (k-p.1-p.2))) ∧
      Summable (ψCubeCoeff w z) := by
  have hs := ψCoeff_summable hw h₁ z
  have hn : 0 ≤ ψCoeff w z := ψCoeff_nonneg w z
  have hp := (hs.mul_of_nonneg hs hn hn).mul_of_nonneg hs
    (fun p => mul_nonneg (hn _) (hn _)) hn
  let g (p : Grid 4 × (Grid 4 × Grid 4)) :=
    ψCoeff w z p.2.1 * ψCoeff w z p.2.2 * ψCoeff w z (p.1-p.2.1-p.2.2)
  have hg : Summable g := tripleIndex.summable_iff.mpr hp
  have h := (summable_prod_of_nonneg (f := g)
    (fun p => mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _))).mp hg
  exact ⟨h.1,h.2.mul_left (w^4)⟩

/-- Inverse Fourier transform of the rescaled threefold convolution. -/
def ψCube : UnitTorusL2 :=
  let c (k : Grid 4) := (ψCubeCoeff w z k : ℂ)
  have hs : Summable (fun k => ‖c k‖) := by
    simp only [c,Complex.norm_real,Real.norm_of_nonneg (ψCubeCoeff_nonneg w z _)]
    exact (ψCube_sums hw h₁ z).2
  have hl : Memℓp c 1 := memℓp_gen (by simpa using hs)
  let x : lp (fun _ : Grid 4 => ℂ) 2 := ⟨c,hl.of_exponent_ge (by norm_num)⟩
  (torusOperatorFourierBasis 1).repr.symm x

theorem ψCube_repr (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (ψCube hw h₁ z) k = (ψCubeCoeff w z k : ℂ) := by
  unfold ψCube
  dsimp only
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem triple_box {k p q : Grid 4} (hk : k ∈ lowBox w) (hp : p ∈ lowBox w)
    (hq : q ∈ lowBox w) (i : Fin 4) : |((k-p-q) i : ℝ)| ≤ 3*w⁻¹ := by
  simp only [Pi.sub_apply,Int.cast_sub]
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp (lowBox_bound hk i)
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp (lowBox_bound hp i)
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp (lowBox_bound hq i)
  exact abs_le.mpr ⟨by linarith only [hk₁,hp₂,hq₂],by linarith only [hk₂,hp₁,hq₁]⟩

include hw h₁ in
theorem ψCubeCoeff_lower (k : Grid 4) (hk : k ∈ lowBox w) :
    lowConstant^3 * w^2 ≤ ψCubeCoeff w z k := by
  have hc := lowConstant_pos
  have hn := ψCoeff_nonneg w z
  have hl (p : Grid 4) (hp : p ∈ lowBox w) : lowConstant*w^2 ≤ ψCoeff w z p :=
    ψ_coeff_lower hw h₁ z p fun i =>
      (lowBox_bound hp i).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs := (ψCube_sums hw h₁ z).1 k
  let s := lowBox w ×ˢ lowBox w
  calc
    _ = w^4 * (w⁻¹^4 * w⁻¹^4 * (lowConstant*w^2)^3) := by field_simp; ring
    _ ≤ w^4 * (∑ _ ∈ s, (lowConstant*w^2)^3) := by
      unfold s
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_self_le_mul_self (by positivity) (lowBox_card hw)) (by positivity)) (by positivity)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hs.sum_le_tsum s
        (fun _ _ => mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _)))) (by positivity)
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨h₁',h₂'⟩ := Finset.mem_product.mp hp
      rw [pow_succ _ 2,sq (lowConstant*w^2)]
      exact mul_le_mul (mul_le_mul (hl p.1 h₁') (hl p.2 h₂') (by positivity) (hn _))
        (ψ_coeff_lower hw h₁ z _ (triple_box hk h₁' h₂')) (by positivity)
        (mul_nonneg (hn _) (hn _))

theorem ψCube_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box),
      c ≤ (⟪ψCube hw h₁ z,K w z (ψCube hw h₁ z)⟫_ℂ).re := by
  have hc := lowConstant_pos
  refine ⟨lowConstant * (lowConstant^3)^2,by positivity,?_⟩
  intro w hw h₁ z
  refine K_lower_of_box hw h₁ z _ (pow_nonneg hc.le 3) fun k hk => ?_
  rw [ψCube_repr,Complex.norm_real,Real.norm_of_nonneg (ψCubeCoeff_nonneg _ _ _)]
  exact ψCubeCoeff_lower hw h₁ z k hk

end Critical.ShortTest.HeatVectors

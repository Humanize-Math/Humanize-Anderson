import Critical.DecayExpKernel
import Critical.DecayRitzUniform

/-! Exponential moments and conjugation bounds uniform in the anisotropic kinetic cube. We use the periodization argument of FixedMass.ScreeningCorrectionExponentialMoment. -/
noncomputable section
namespace Critical.Decay.MatrixLine
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace ENNReal ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

private theorem eighth_power_mul_exp_neg_le_factorial {s : ℝ} (hs : 0 ≤ s) :
    s ^ 8 * Real.exp (-s) ≤ ((Nat.factorial 8 : ℕ) : ℝ) := by
  have hFac : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by
    exact_mod_cast Nat.factorial_pos 8
  have h := (div_le_iff₀ hFac).1 (Real.pow_div_factorial_le_exp s hs 8)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-s)).le
  refine h'.trans_eq ?_
  calc
    Real.exp s * (Nat.factorial 8 : ℝ) * Real.exp (-s) =
        (Nat.factorial 8 : ℝ) * (Real.exp s * Real.exp (-s)) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Both row and column moments with an exponential weight remain
bounded as the physical screening radius tends to zero. -/
theorem second_moment :
    ∃ β M : ℝ, 0 < β ∧ 0 ≤ M ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) → ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      (∀ x : UnitTorus, (∫ y : UnitTorus, ‖convolution G (r ^ 2) (x,y)‖ *
        dist x y ^ 2 * Real.exp (β * (dist x y / r))) ≤ M) ∧
      (∀ y : UnitTorus, (∫ x : UnitTorus, ‖convolution G (r ^ 2) (x,y)‖ *
        dist x y ^ 2 * Real.exp (β * (dist x y / r))) ≤ M) := by
  obtain ⟨B,γ,hB,hγ,hExp⟩ := exponential
  obtain ⟨E,hE,hMoment⟩ := exists_torusSecondMoment_le_of_power_bounds
  let β := γ / 2
  have hβ : 0 < β := half_pos hγ
  let C := (Nat.factorial 8 : ℝ) / β ^ 8
  let A := B * max 1 C
  have hA : 0 ≤ A := mul_nonneg hB (zero_le_one.trans (le_max_left _ _))
  refine ⟨β,E * A,hβ,mul_nonneg hE hA,?_⟩
  intro G hG r hr hr₁ hStep
  let V (x : UnitTorus) := ‖convolution G (r ^ 2) (x,0)‖ * Real.exp (β * (dist x 0 / r))
  have hV : Continuous V := by
    refine (((continuous_convolution hG (pow_pos hr 2)).comp (continuous_id.prodMk continuous_const)).norm).mul ?_
    exact Real.continuous_exp.comp (continuous_const.mul ((continuous_dist.comp
      (continuous_id.prodMk continuous_const)).div_const r))
  have hV₀ (x : UnitTorus) : 0 ≤ V x := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hVr (x : UnitTorus) : V x ≤ (B / r ^ 6) * Real.exp (-β * (dist x 0 / r)) := by
    refine (mul_le_mul_of_nonneg_right (hExp hG hr hr₁ hStep x 0) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [β]
    ring
  have hB' : B ≤ A := by
    dsimp only [A]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) C) hB
  have hNear (x : UnitTorus) : V x ≤ A / r ^ 6 := by
    refine (hVr x).trans ?_
    exact mul_le_of_le_one_right (div_nonneg hB (pow_nonneg hr.le _))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (div_nonneg dist_nonneg hr.le))) |>.trans
      (div_le_div_of_nonneg_right hB' (pow_nonneg hr.le _))
  have hFar (x : UnitTorus) : dist x 0 ^ 8 * V x ≤ A * r ^ 2 := by
    let d := dist x (0 : UnitTorus)
    have hD₀ : 0 ≤ d := dist_nonneg
    have hPow₀ : 0 ≤ β * (d / r) := mul_nonneg hβ.le (div_nonneg hD₀ hr.le)
    have hPow := eighth_power_mul_exp_neg_le_factorial hPow₀
    have hScale : d ^ 8 * Real.exp (-β * (d / r)) ≤ C * r ^ 8 := by
      have h := mul_le_mul_of_nonneg_right hPow (div_nonneg (pow_nonneg hr.le 8) (pow_nonneg hβ.le 8))
      convert h using 1 <;> (dsimp only [C]; field_simp [hr.ne',hβ.ne'] <;> ring)
    calc
      _ ≤ d ^ 8 * ((B / r ^ 6) * Real.exp (-β * (d / r))) := mul_le_mul_of_nonneg_left (hVr x) (pow_nonneg hD₀ _)
      _ = (B / r ^ 6) * (d ^ 8 * Real.exp (-β * (d / r))) := by ring
      _ ≤ (B / r ^ 6) * (C * r ^ 8) := mul_le_mul_of_nonneg_left hScale (div_nonneg hB (pow_nonneg hr.le _))
      _ = (B * C) * r ^ 2 := by field_simp [hr.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hB) (sq_nonneg _)
  have hOrigin := hMoment hA hr V hV hV₀ (fun x => ⟨hNear x,hFar x⟩)
  let F (z : UnitTorus) := V z * dist z 0 ^ 2
  have hShiftDist (x y : UnitTorus) : dist (x - y) 0 = dist x y := by simpa only [sub_self] using dist_sub_right x y y
  have hNeg : MeasurePreserving (MeasurableEquiv.neg UnitTorus) volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
      (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
      (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ))))
  have hId (x y : UnitTorus) : ‖convolution G (r ^ 2) (x,y)‖ * dist x y ^ 2 *
      Real.exp (β * (dist x y / r)) = F (x - y) := by
    simp only [F,V,hShiftDist,convolution_sub G (r ^ 2) x y]
    ring
  constructor
  · intro x
    simp_rw [hId]
    let e := (MeasurableEquiv.neg UnitTorus).trans (MeasurableEquiv.addLeft x)
    have he : MeasurePreserving e volume volume := (measurePreserving_add_left volume x).comp hNeg
    have hInt := MeasurePreserving.integral_comp' (f := e) he F
    change (∫ y : UnitTorus, F (x + -y)) = ∫ y : UnitTorus, F y at hInt
    simp only [← sub_eq_add_neg] at hInt
    exact hInt.le.trans hOrigin
  · intro y
    simp_rw [hId]
    have hInt := MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (-y)) (measurePreserving_add_right volume (-y)) F
    change (∫ x : UnitTorus, F (x + -y)) = ∫ x : UnitTorus, F x at hInt
    simp only [← sub_eq_add_neg] at hInt
    exact hInt.le.trans hOrigin

end Critical.Decay.MatrixLine

namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Modes MatrixLine
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

theorem matrix_cost :
    ∃ β B : ℝ, 0 < β ∧ 0 ≤ B ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
      ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → KernelCost (matrixHeat G hG) w β B := by
  obtain ⟨β,M,hβ,hM,he⟩ := second_moment
  refine ⟨β,8*M,hβ,by positivity,?_⟩
  intro G hG w hw h₁ hπ ψ k h hk
  let K := convolution G (w^2)
  let J := fun z : UnitTorus × UnitTorus =>
    ‖K z‖*dist z.1 z.2^2*Real.exp (β*(dist z.1 z.2/w))
  have hc : Continuous J :=
    ((continuous_convolution hG (pow_pos hw 2)).norm.mul
      ((continuous_fst.dist continuous_snd).pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.dist continuous_snd).div_const _)))
  rw [operator_eq hG (pow_pos hw 2),show k^2*(8*M) = 8*k^2*M by ring]
  refine kernel h _ _ _ J hc ?_ (he hG hw h₁ hπ).1 (he hG hw h₁ hπ).2
  intro x y
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity : 0 ≤ ‖K (x,y)‖ * dist x y^2)
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hw).mpr hk)
    (dist_nonneg (x := x) (y := y))).trans_eq (by ring)

end Critical.Decay


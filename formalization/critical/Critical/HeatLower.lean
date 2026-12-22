import Critical.HeatVectors

/-!
# Uniform low-frequency mass for the short test

The box of radius floor(1/w) has at least w⁻⁴ modes. We bound the
heat coefficients on the threefold box as well, so the very same
constant can be used after a threefold convolution.
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

def lowBox (w : ℝ) : Finset (Grid 4) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-⌊w⁻¹⌋ : ℤ) ⌊w⁻¹⌋

theorem lowBox_bound {w : ℝ} {k : Grid 4} (hk : k ∈ lowBox w) (i : Fin 4) :
    |(k i : ℝ)| ≤ w⁻¹ := by
  have hi := Fintype.mem_piFinset.mp hk i
  rw [Finset.mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg] at hi
  exact abs_le.mpr ⟨neg_le.mp hi.1,hi.2⟩

theorem lowBox_card {w : ℝ} (hw : 0 < w) : w⁻¹^4 ≤ ((lowBox w).card : ℝ) := by
  have hd : (0:ℤ) ≤ ⌊w⁻¹⌋ := Int.floor_nonneg.mpr (by positivity)
  have ht : w⁻¹ ≤ ((Finset.Icc (-⌊w⁻¹⌋ : ℤ) ⌊w⁻¹⌋).card : ℝ) := by
    have h := Int.card_Icc_of_le (a := -⌊w⁻¹⌋) (b := ⌊w⁻¹⌋) (by omega)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    have hh : (0:ℝ) ≤ ⌊w⁻¹⌋ := by exact_mod_cast hd
    linarith only [h',hh,Int.lt_floor_add_one w⁻¹]
  rw [lowBox,Fintype.card_piFinset_const,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 4

private def cap : ℝ := 1 + 2 * (4 * (2 * Real.pi * 3)^2)

def lowConstant : ℝ := Real.exp (-cap)

theorem lowConstant_pos : 0 < lowConstant := Real.exp_pos _

def ψCoeff (w : ℝ) (z : Record.Box) (k : Grid 4) : ℝ :=
  w^2 * Real.exp (-(w^2 * (matrixSymbol z.matrix k - 1)))

theorem ψCoeff_nonneg (w : ℝ) (z : Record.Box) (k : Grid 4) :
    0 ≤ ψCoeff w z k := by unfold ψCoeff; positivity

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

theorem ψ_coeff (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (ψ hw h₁ z) k = (ψCoeff w z k : ℂ) :=
  ψ_repr hw h₁ z k

include hw h₁ in
private theorem box_energy (k : Grid 4) (hk : ∀ i, |(k i : ℝ)| ≤ 3*w⁻¹) :
    w^2 * matrixSymbol z.matrix k ≤ cap := by
  have hf : w^2 * frequency k ≤ 4 * (2*Real.pi*3)^2 := by
    unfold frequency
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Fin 4, (2*Real.pi*3)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_pow,← sq_abs,gridPoint,div_one,abs_mul,abs_mul,abs_of_pos hw,
          abs_of_pos (by positivity : 0 < 2*Real.pi)]
        refine pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk i)
            (by positivity : 0 ≤ 2*Real.pi)) hw.le).trans_eq ?_) 2
        field_simp
      _ = _ := by simp
  have hu : matrixSymbol z.matrix k ≤ 1 + 2*frequency k := (a z).upper k
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg w)).trans ?_
  unfold cap
  linarith only [hf,pow_le_pow_left₀ hw.le h₁ 2]

include hw h₁ in
theorem ψ_coeff_lower (k : Grid 4) (hk : ∀ i, |(k i : ℝ)| ≤ 3*w⁻¹) :
    lowConstant * w^2 ≤ ψCoeff w z k := by
  rw [ψCoeff,mul_comm (w^2)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [box_energy hw h₁ z k hk,sq_nonneg w])) (sq_nonneg _)

include hw h₁ in
theorem K_coeff_lower (k : Grid 4) (hk : ∀ i, |(k i : ℝ)| ≤ 3*w⁻¹) :
    lowConstant ≤ (w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k) := by
  have hx : 0 < matrixSymbol z.matrix k := (a z).pos k
  have ht := sq_pos_of_pos hw
  calc
    _ ≤ freeHeatSymbol (w^2) (matrixSymbol z.matrix k) := by
      rw [freeHeatSymbol,neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (box_energy hw h₁ z k hk))
    _ = _ := (cutoffGreenSymbol_mul_correctionSymbol ht hx).symm
    _ ≤ _ := by
      rw [mul_comm (cutoffGreenSymbol _ _)]
      exact mul_le_mul_of_nonneg_right (correctionSymbol_le_inv_time ht hx)
        (cutoffGreenSymbol_pos ht hx).le

include hw in
theorem K_quadratic (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => ((w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k)) *
      ‖(torusOperatorFourierBasis 1).repr u k‖^2) (⟪u,K w z u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e u k,e (K w z u) k⟫_ℂ)
      ⟪e u,e (K w z u)⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e u k,e (K w z u) k⟫_ℂ).re
  rw [show e (K w z u) k =
    (((w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k) : ℝ):ℂ) • e u k
      from K_repr hw z u k,inner_smul_right,Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

include hw h₁ in
theorem K_lower_of_box {d : ℝ} (u : UnitTorusL2) (hd : 0 ≤ d)
    (hu : ∀ k ∈ lowBox w, d * w^2 ≤ ‖(torusOperatorFourierBasis 1).repr u k‖) :
    lowConstant * d^2 ≤ (⟪u,K w z u⟫_ℂ).re := by
  have hh := K_quadratic hw z u
  have hn (k : Grid 4) : 0 ≤ (w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k) :=
    mul_nonneg (by positivity) (cutoffGreenSymbol_pos (sq_pos_of_pos hw) ((a z).pos k)).le
  rw [← hh.tsum_eq]
  refine le_trans ?_ (hh.summable.sum_le_tsum (lowBox w)
    (fun k _ => mul_nonneg (hn k) (sq_nonneg _)))
  calc
    _ = w⁻¹^4 * (lowConstant * (d*w^2)^2) := by field_simp; ring
    _ ≤ ∑ _ ∈ lowBox w, lowConstant * (d*w^2)^2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (lowBox_card hw)
        (mul_nonneg lowConstant_pos.le (sq_nonneg _))
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul (K_coeff_lower hw h₁ z k ?_)
        (pow_le_pow_left₀ (by positivity) (hu k hk) 2) (sq_nonneg _) (hn k)
      intro i
      exact (lowBox_bound hk i).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem ψ_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box),
      c ≤ (⟪ψ hw h₁ z,K w z (ψ hw h₁ z)⟫_ℂ).re := by
  have hc := lowConstant_pos
  refine ⟨lowConstant * lowConstant^2,by positivity,?_⟩
  intro w hw h₁ z
  refine K_lower_of_box hw h₁ z _ hc.le fun k hk => ?_
  rw [ψ_coeff,Complex.norm_real,Real.norm_of_nonneg (ψCoeff_nonneg _ _ _)]
  exact ψ_coeff_lower hw h₁ z k (fun i =>
    (lowBox_bound hk i).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

end Critical.ShortTest.HeatVectors

import Critical.ContactEighthState

/-! The reference correction changes by a multiplier with more than
five eighths of the heat time left. Its zero mode does not change. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y : Contact Ω δ)


private theorem relative_correction (ht : 0 < t) (hx : 0 < x) (hxu : x ≤ u)
    (he : 0 ≤ ε) (hd : u-x ≤ 8*ε*x) :
    correctionSymbol t x - correctionSymbol t u ≤
      8*ε*(1+t*x)*correctionSymbol t x := by
  have hc := correctionSymbol_pos ht hx
  have hu := mul_pos ht (hx.trans_le hxu)
  have hk : 0 < Real.exp (t*u)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hf := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*x-t*u))
    (Real.exp_pos (t*u)).le
  rw [← Real.exp_add,sub_add_cancel] at hf
  have h₀ : Real.exp (t*u)-Real.exp (t*x) ≤ t*(u-x)*Real.exp (t*u) := by
    linarith only [hf]
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd ht.le)
    (Real.exp_pos _).le)
  have h₂ : Real.exp (t*u)-Real.exp (t*x) ≤ 8*ε*(1+t*x)*(Real.exp (t*u)-1) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hxu ht.le).trans
      (show t*u ≤ Real.exp (t*u)-1 by linarith only [Real.add_one_le_exp (t*u)])) he]
  have h₃ : correctionSymbol t x * (Real.exp (t*x)-1) = x :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))).ne'
  have h₄ : correctionSymbol t u * (Real.exp (t*u)-1) = u := div_mul_cancel₀ _ hk.ne'
  apply le_of_mul_le_mul_right _ hk
  linarith only [mul_le_mul_of_nonneg_left h₂ hc.le,h₃,h₄,hxu]

private theorem decaying_correction (ht : 0 < t) (hx : 0 < x) :
    (1+t*x)*correctionSymbol t x ≤ 64/t*Real.exp (-(3/4)*t*x) := by
  have h₁ : correctionSymbol t x * (Real.exp (t*x)-1) = x :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))).ne'
  have h₂ := (le_div_iff₀ ht).mp (show correctionSymbol t x ≤ 1/t from
    (correctionSymbol_le_inv_time ht hx).trans_eq (one_div _).symm)
  have h₃ : t*correctionSymbol t x*Real.exp (t*x) ≤ 1+t*x := by
    linarith only [h₂,congrArg (t*·) h₁]
  have h₄ : 1+t*x ≤ 8*Real.exp (t*x/8) := by
    linarith only [Real.add_one_le_exp (t*x/8)]
  apply le_of_mul_le_mul_right _ (mul_pos ht (Real.exp_pos (t*x)))
  calc
    _ ≤ (1+t*x)^2 := by linarith only [mul_le_mul_of_nonneg_left h₃
                          (show 0 ≤ 1+t*x by positivity)]
    _ ≤ (8*Real.exp (t*x/8))^2 := pow_le_pow_left₀ (by positivity) h₄ _
    _ = _ := by
      rw [mul_pow,sq (Real.exp _),← Real.exp_add,mul_mul_mul_comm (64/t),
        div_mul_cancel₀ _ ht.ne',← Real.exp_add]
      congr 2
      · norm_num
      · ring

private theorem correction_change (ht : 0 < t) (hx : 0 < x) (hxu : x ≤ u)
    (he : 0 ≤ ε) (hd : u-x ≤ 8*ε*x) {v : ℝ} (hv : 5*v ≤ 6*x) :
    correctionSymbol t x - correctionSymbol t u ≤
      512*ε/t*Real.exp (-(5/8)*t*v) := by
  refine (relative_correction ht hx hxu he hd).trans ?_
  rw [mul_assoc]
  have hh := mul_le_mul_of_nonneg_left (decaying_correction ht hx) (by positivity : 0 ≤ 8*ε)
  rw [← mul_assoc _ (64/t),show 8*ε*(64/t) = 512*ε/t by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hv ht.le]))
    (by positivity))

theorem correction_abs (ht : 0 < t) (he : 0 ≤ ε) (hu : ε ≤ 1/32)
    (hG : matrixCube G₀ ε) (k : Grid 4) :
    |correctionSymbol t (massiveFrequency 1 k) - correctionSymbol t (matrixSymbol G₀ k)| ≤
      512*ε/t*Real.exp (-(5/8)*t*matrixSymbol G₀ k) := by
  have hb := abs_le.mp (hG.bound he k)
  have hv := massiveFrequency_pos zero_lt_one k
  have hf : 0 ≤ frequency k := by linarith only [show 1 ≤ 1+frequency k from massiveFrequency_ge 1 k]
  have h₀ : massiveFrequency 1 k = 1+frequency k := rfl
  have hh := mul_le_mul_of_nonneg_right hu hf
  have hg : 0 < matrixSymbol G₀ k := by linarith only [hb.1,hf,hh,h₀]
  rcases le_total (massiveFrequency 1 k) (matrixSymbol G₀ k) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Screen.corr_antitone ht hv h))]
    exact correction_change ht hv h he (by linarith only [hb.2,he,mul_nonneg he hf,congrArg (ε*·) h₀]) (by linarith only [hb.2,hf,hh,h₀])
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Screen.corr_antitone ht hg h))]
  have hl : frequency k ≤ 2*matrixSymbol G₀ k := by linarith only [hb.1,hf,hh,h₀]
  exact correction_change ht hg h he
    (by linarith only [hb.1,mul_le_mul_of_nonneg_left hl he]) (by linarith only [hg])


end Critical.Trajectory.FirstContact.Contact

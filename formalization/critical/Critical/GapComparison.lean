import Critical.GapSymbol

/-!
# Changing to the fixed measurement matrix in (calM)

A one-sided ellipticity comparison suffices. Decreasing a frequency
by the factor b = 1 − δ/64 costs at most the drift from time bt to t
of the isotropic screening operator. In particular at least half the
spectral gap remains when the measurement uses the identity matrix.
-/
noncomputable section
namespace Critical.Screen
open PAM4D FixedMass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

def Near (a : RealAxis.HeatSymbol) (δ : ℝ) : Prop :=
  ∀ k, (1-δ/64)*massiveFrequency 1 k ≤ a.ω k

def iso : RealAxis.HeatSymbol where
  ω := massiveFrequency 1
  lower k := by linarith only [massiveFrequency_pos zero_lt_one k]
  upper k := by
    have hk : 1 ≤ 1 + frequency k := massiveFrequency_ge 1 k
    change 1 + frequency k ≤ _
    linarith only [hk]

variable {a : RealAxis.HeatSymbol} {δ t : ℝ}

theorem corr_iso (ht : 0 < t) : corr iso t = freeCorrection 1 t zero_lt_one ht := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [corr_repr iso ht,freeCorrection_repr]
  rfl

theorem near_iso (hd : 0 < δ) : Near iso δ := by
  intro k
  exact mul_le_of_le_one_left (massiveFrequency_pos zero_lt_one k).le (by linarith only [hd])

/-- The quotient x/(exp(tx)−1) is decreasing in energy for fixed
positive t. Both inequalities here are supporting lines of exp. -/
theorem corr_antitone {x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hxy : x ≤ y) :
    correctionSymbol t y ≤ correctionSymbol t x := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t*x))) (Real.exp_pos (t*x)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  have hf := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*y-t*x)) (Real.exp_pos (t*x)).le
  rw [← Real.exp_add,sub_add_cancel] at hf
  rw [correctionSymbol,correctionSymbol,div_le_div_iff₀
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht (hx.trans_le hxy))))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx)))]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_left hf hx.le]

theorem corr_rescale {b x y : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hb : 0 < b) (hb' : b ≤ 1) (hy : b*x ≤ y) :
    correctionSymbol t y ≤ correctionSymbol (t*b) x := by
  refine (corr_antitone ht (mul_pos hb hx) hy).trans ?_
  have he : correctionSymbol t (b*x) = b*correctionSymbol (t*b) x := by
    rw [correctionSymbol,correctionSymbol,← mul_assoc,← mul_div_assoc]
  rw [he]
  exact mul_le_of_le_one_left (correctionSymbol_pos (mul_pos ht hb) hx).le hb'

theorem Near.compare (h : Near a δ) (hd : 0 < δ) (hle : δ ≤ 1) (ht : 0 < t)
    (u : UnitTorusL2) :
    (⟪corr a t u,u⟫_ℂ).re ≤
      (⟪freeCorrection 1 t zero_lt_one ht u,u⟫_ℂ).re + δ/2/t*‖u‖^2 := by
  let b := 1-δ/64
  have hb : 1/2 ≤ b := by unfold b; linarith only [hle]
  have hb' : b ≤ 1 := by unfold b; linarith only [hd]
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hs : 0 < t*b := mul_pos ht hp
  have hst : t*b ≤ t := mul_le_of_le_one_right ht.le hb'
  have hu : (⟪corr a t u,u⟫_ℂ).re ≤ (⟪corr iso (t*b) u,u⟫_ℂ).re := by
    refine hasSum_le (fun k => ?_) (corr_sum a ht u) (corr_sum iso hs u)
    exact mul_le_mul_of_nonneg_right
      (corr_rescale ht (massiveFrequency_pos zero_lt_one k) hp hb' (h k)) (sq_nonneg _)
  have hc : 4/(t*b)^2*(t-t*b) ≤ δ/2/t := by
    have hhalf : t/2 ≤ t*b := by linarith only [mul_le_mul_of_nonneg_left hb ht.le]
    calc
      _ ≤ 4/(t/2)^2*(t-t*b) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hhalf 2)) (sub_nonneg.mpr hst)
      _ = δ/4/t := by unfold b; field_simp; ring
      _ ≤ δ/2/t := div_le_div_of_nonneg_right (by linarith only [hd]) ht.le
  rw [← corr_iso ht]
  linarith only [hu,corr_drop iso hs hst u,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)]

theorem Near.half (h : Near a δ) (hd : 0 < δ) (hle : δ ≤ 1) (ht : 0 < t)
    (u : UnitTorusL2) {q : ℝ} (hg : δ/t*‖u‖^2 ≤ q+(⟪corr a t u,u⟫_ℂ).re) :
    δ/2/t*‖u‖^2 ≤ q+(⟪freeCorrection 1 t zero_lt_one ht u,u⟫_ℂ).re := by
  rw [show δ/t = 2*(δ/2/t) by ring] at hg
  linarith only [hg,h.compare hd hle ht u]

end Critical.Screen


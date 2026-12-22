import Critical.ReadoutSymbols
import Critical.HeatReturn

/-!
# From the screened spectral gap to (Bcoer)

Work at the physical radius r. Above a fixed scaled energy, a quadratic
lower bound on the exponential makes r² L_r small. Below it, ellipticity
gives a fixed lower bound on the isotropic heat multiplier. The resulting
constant depends only on the gap and ellipticity, uniformly in the
radius, the choice of reference symbol and the underlying potential.
-/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {r δ : ℝ}

def gapCost (δ : ℝ) := Real.exp (16/δ)

theorem gapCost_pos (δ : ℝ) : 0 < gapCost δ := Real.exp_pos _

private theorem exp_quadratic {t : ℝ} (ht : 0 < t) :
    t^2/4 ≤ Real.exp t - 1 := by
  have he := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (t/2)) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at he
  linarith only [he,ht]

/-- Comparison with an arbitrary uniformly elliptic symbol x. The
Euclidean massive energy y is bounded above by κ times x. -/
theorem correction_pointwise {t x y κ : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hy : y ≤ κ*x) :
    t*correctionSymbol t x ≤ δ/2 + Real.exp (8*κ/δ)*freeHeatSymbol t y := by
  by_cases he : 8/δ ≤ t*x
  · have hu := mul_pos ht hx
    have hg := exp_quadratic hu
    have hh := (div_le_iff₀ hδ).mp he
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Real.exp_pos _).le (freeHeatSymbol_pos _ _).le)
    rw [correctionSymbol,← mul_div_assoc,div_le_iff₀
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))]
    linarith only [mul_le_mul_of_nonneg_left hh hu.le,mul_le_mul_of_nonneg_left hg hδ.le]
  · have hu : t*correctionSymbol t x ≤ 1 :=
      (mul_le_mul_of_nonneg_left (correctionSymbol_le_inv_time ht hx) ht.le).trans_eq
        (mul_inv_cancel₀ ht.ne')
    refine hu.trans (le_add_of_nonneg_of_le (half_pos hδ).le ?_)
    rw [freeHeatSymbol,← Real.exp_add,Real.one_le_exp_iff]
    have hb : t*y ≤ 8*κ/δ := by
      refine (mul_le_mul_of_nonneg_left hy ht.le).trans ?_
      rw [mul_left_comm, mul_comm (8:ℝ),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge he) hκ
    linarith only [hb]

private theorem form_sum {L : Operator} {a : Grid 4 → ℝ}
    (hL : ∀ u k, (torusOperatorFourierBasis 1).repr (L u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k) (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => a k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪L u,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hs : HasSum (fun k : Grid 4 => ⟪e (L u) k,e u k⟫_ℂ) ⟪e (L u),e u⟫_ℂ :=
    lp.hasSum_inner _ _
  rw [← e.inner_map_map (L u) u]
  apply (hs.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e (L u) k,e u k⟫_ℂ).re
  rw [show e (L u) k = (a k : ℂ) • e u k from hL u k,inner_smul_left,
    Complex.conj_ofReal,Complex.re_ofReal_mul]
  exact congrArg (a k * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

private theorem parseval (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr u k‖^2) (‖u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((torusOperatorFourierBasis 1).repr u)

/-- Only the lower symbol bound is needed. No upper bound or continuity
of the matrix in the radius is used. -/
theorem elliptic_form {κ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ω : Grid 4 → ℝ) (hκ : 0 < κ) (hω : ∀ k, massiveFrequency 1 k ≤ κ*ω k)
    {L : Operator} (hL : ∀ u k, (torusOperatorFourierBasis 1).repr (L u) k =
      (correctionSymbol (r^2) (ω k) : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (u : UnitTorusL2) :
    r^2*(⟪L u,u⟫_ℂ).re ≤ δ/2*‖u‖^2 +
      Real.exp (8*κ/δ)*(⟪massiveHeat 1 (r^2) (sq_pos_of_pos hr) u,u⟫_ℂ).re := by
  have ht := sq_pos_of_pos hr
  have hs := (form_sum hL u).mul_left (r^2)
  have hp := form_sum (massiveHeat_repr (m := 1) ht) u
  refine hasSum_le (fun k => ?_) hs (((parseval u).mul_left (δ/2)).add
    (hp.mul_left (Real.exp (8*κ/δ))))
  have hx : 0 < ω k := pos_of_mul_pos_right
    ((massiveFrequency_pos zero_lt_one k).trans_le (hω k)) hκ.le
  have hc := correction_pointwise ht hx hδ hκ.le (hω k)
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- The reference symbol used in the real-axis argument is already
normalized to ellipticity constant 2. -/
theorem correction_form (a : RealAxis.HeatSymbol) (hr : 0 < r) (hδ : 0 < δ)
    (u : UnitTorusL2) :
    r^2*(⟪a.L (-Real.log r) u,u⟫_ℂ).re ≤ δ/2*‖u‖^2 +
      gapCost δ*(⟪massiveHeat 1 (r^2) (sq_pos_of_pos hr) u,u⟫_ℂ).re := by
  rw [gapCost,show (16:ℝ) = 8*2 by norm_num]
  refine elliptic_form hr hδ a.ω (by norm_num : (0 : ℝ) < 2) a.lower ?_ u
  intro v k
  rw [RealAxis.HeatSymbol.L,torusFourierMultiplier_repr]
  simp only [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log hr]

/-- Equation (Bcoer) on the common physical domain. -/
theorem Bcoer {T : Hamiltonian} (a : RealAxis.HeatSymbol) (hr : 0 < r) (hδ : 0 < δ)
    (hg : ∀ u : UnitTorusDomain, δ*‖(u : UnitTorusL2)‖^2 ≤
      r^2*(⟪a.screened (-Real.log r) T u,(u : UnitTorusL2)⟫_ℂ).re)
    (u : UnitTorusDomain) :
    δ/2*‖(u : UnitTorusL2)‖^2 ≤ r^2*(⟪T u,(u : UnitTorusL2)⟫_ℂ).re +
      gapCost δ*(⟪massiveHeat 1 (r^2) (sq_pos_of_pos hr) u,(u : UnitTorusL2)⟫_ℂ).re := by
  have hu := hg u
  rw [RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_re] at hu
  linarith only [hu,correction_form a hr hδ (u : UnitTorusL2)]

theorem Bcoer_add {T : Hamiltonian} (a : RealAxis.HeatSymbol) (hr : 0 < r) (hδ : 0 < δ)
    (hg : ∀ u : UnitTorusDomain, δ*‖(u : UnitTorusL2)‖^2 ≤
      r^2*(⟪a.screened (-Real.log r) T u,(u : UnitTorusL2)⟫_ℂ).re)
    {J : Operator} (hj : ∀ u, 0 ≤ (⟪J u,u⟫_ℂ).re) (u : UnitTorusDomain) :
    δ/2*‖(u : UnitTorusL2)‖^2 ≤ r^2*(⟪T u + J u,(u : UnitTorusL2)⟫_ℂ).re +
      gapCost δ*(⟪massiveHeat 1 (r^2) (sq_pos_of_pos hr) u,(u : UnitTorusL2)⟫_ℂ).re := by
  rw [inner_add_left,Complex.add_re]
  exact (Bcoer a hr hδ hg u).trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hj _)) (sq_nonneg _)) le_rfl)

private theorem diagonal_real {L : Operator} {a : Grid 4 → ℝ}
    (hL : ∀ u k, (torusOperatorFourierBasis 1).repr (L u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (u : UnitTorusL2) : (⟪L u,u⟫_ℂ).im = 0 := by
  let e := (torusOperatorFourierBasis 1).repr
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,← e.inner_map_map u,← e.inner_map_map (L u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e u k,e (L u) k⟫_ℂ = ⟪e (L u) k,e u k⟫_ℂ
  simp only [e,hL,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem reference_real (a : RealAxis.HeatSymbol) (s : ℝ) (u : UnitTorusL2) :
    (⟪a.L s u,u⟫_ℂ).im = 0 := by
  apply diagonal_real (a := fun k => correctionSymbol (RealAxis.HeatSymbol.time s) (a.ω k))
  intro v k
  rw [RealAxis.HeatSymbol.L,torusFourierMultiplier_repr]

theorem screened_real {T : Hamiltonian}
    (ht : ∀ u, (⟪T u,(u : UnitTorusL2)⟫_ℂ).im = 0)
    (a : RealAxis.HeatSymbol) (s : ℝ) (u : UnitTorusDomain) :
    (⟪a.screened s T u,(u : UnitTorusL2)⟫_ℂ).im = 0 := by
  rw [RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_im,ht,reference_real,add_zero]

variable {d : ℝ}

theorem freeCorrection_real (hd : 0 < d) (u : UnitTorusL2) :
    (⟪freeCorrection 1 (d^2) zero_lt_one (sq_pos_of_pos hd) u,u⟫_ℂ).im = 0 :=
  diagonal_real (freeCorrection_repr zero_lt_one (sq_pos_of_pos hd)) u

theorem freeCorrection_nonneg (hd : 0 < d) (u : UnitTorusL2) :
    0 ≤ (⟪freeCorrection 1 (d^2) zero_lt_one (sq_pos_of_pos hd) u,u⟫_ℂ).re := by
  have ht := sq_pos_of_pos hd
  refine hasSum_le (fun k => ?_) hasSum_zero (form_sum (freeCorrection_repr zero_lt_one ht) u)
  exact mul_nonneg (correctionSymbol_pos ht (massiveFrequency_pos zero_lt_one _)).le (sq_nonneg _)

/-- The extra isotropic correction at the observation scale preserves
the lower form estimate with exactly the same constants. -/
theorem Bcoer_free {T : Hamiltonian} (a : RealAxis.HeatSymbol)
    (hr : 0 < r) (hd : 0 < d) (hδ : 0 < δ)
    (hg : ∀ u : UnitTorusDomain, δ*‖(u : UnitTorusL2)‖^2 ≤
      r^2*(⟪a.screened (-Real.log r) T u,(u : UnitTorusL2)⟫_ℂ).re) (u : UnitTorusDomain) :
    δ/2*‖(u : UnitTorusL2)‖^2 ≤
      r^2*(⟪T u + freeCorrection 1 (d^2) zero_lt_one (sq_pos_of_pos hd) u,(u : UnitTorusL2)⟫_ℂ).re +
      gapCost δ*(⟪massiveHeat 1 (r^2) (sq_pos_of_pos hr) u,(u : UnitTorusL2)⟫_ℂ).re :=
  Bcoer_add a hr hδ hg (freeCorrection_nonneg hd) u


end Critical.Readout


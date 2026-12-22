import Critical.Observable
import FixedMass.ScaleResolvent
import PAM4D.TorusWardFirstMode

/-!
# Free symbols in the mass observable (§14)

The formal expression P⁻¹ᐟ² L_d P⁻¹ᐟ² is implemented by a single bounded
multiplier. Its construction never applies an inverse heat operator to
an arbitrary L² vector. The heat sandwich is an identity of bounded
operators. The constant mode supplies the physical normalization.
-/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

def zeroMode : UnitTorusL2 := torusOperatorMode 1 0

theorem zeroMode_ae : ⇑zeroMode =ᵐ[(volume : Measure UnitTorus)] fun _ => 1 := by
  simpa only [zeroMode,inv_one,one_pow,Complex.ofReal_one] using torusOperatorMode_zero_coe (L := 1)

theorem zeroMode_unit : ‖zeroMode‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one 0

private theorem frequency_zero : massiveFrequency 1 0 = 1 := by
  simp [massiveFrequency,periodicFrequency,squareSum]

def Phalf (r : ℝ) (hr : 0 < r) : Operator :=
  massiveHeat 1 (r^2/2) (half_pos (sq_pos_of_pos hr))

private theorem diagonal_symm {T : Operator} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (u v : UnitTorusL2) : ⟪u,T v⟫_ℂ = ⟪T u,v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (T u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e u k,e (T v) k⟫_ℂ = ⟪e (T u) k,e v k⟫_ℂ
  simp only [e,ht,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

private theorem diagonal_mode {T : Operator} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (k : Grid 4) :
    T (torusOperatorMode 1 k) = (a k : ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [ht,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

variable {r d : ℝ}

theorem Phalf_repr (hr : 0 < r) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (Phalf r hr u) k =
      (freeHeatSymbol (r^2/2) (massiveFrequency 1 k) : ℂ) *
        (torusOperatorFourierBasis 1).repr u k :=
  massiveHeat_repr _ u k

theorem Phalf_mode (hr : 0 < r) (k : Grid 4) :
    Phalf r hr (torusOperatorMode 1 k) =
      (freeHeatSymbol (r^2/2) (massiveFrequency 1 k) : ℂ) • torusOperatorMode 1 k :=
  diagonal_mode (Phalf_repr hr) k

theorem Phalf_inner (hr : 0 < r) (u v : UnitTorusL2) :
    ⟪u,Phalf r hr v⟫_ℂ = ⟪Phalf r hr u,v⟫_ℂ :=
  diagonal_symm (Phalf_repr hr) u v

theorem Phalf_selfAdjoint (hr : 0 < r) : IsSelfAdjoint (Phalf r hr) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v => (Phalf_inner hr u v).symm

theorem Phalf_heat (hr : 0 < r) :
    Phalf r hr zeroMode = (Real.exp (-(r^2)/2) : ℂ) • zeroMode := by
  rw [zeroMode,Phalf_mode,frequency_zero,freeHeatSymbol,mul_one,neg_div]

theorem Phalf_norm (hr : 0 < r) : ‖Phalf r hr‖ ≤ 1 :=
  (massiveHeat_norm_le (half_pos (sq_pos_of_pos hr))).trans
    (freeHeatSymbol_le_one (by positivity) zero_le_one)

theorem Phalf_square (hr : 0 < r) :
    Phalf r hr * Phalf r hr = massiveHeat 1 (r^2) (sq_pos_of_pos hr) := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,Phalf_repr,Phalf_repr,massiveHeat_repr,← mul_assoc,
    ← Complex.ofReal_mul,freeHeatSymbol,freeHeatSymbol,← Real.exp_add]
  congr 3
  ring

/-- K_{d,0} is the eigenvalue at the constant mode. -/
theorem short_constant (hd : 0 < d) :
    cutoffGreen 1 (d^2) zero_lt_one (sq_pos_of_pos hd) zeroMode =
      (cutoffGreenSymbol (d^2) 1 : ℂ) • zeroMode := by
  simpa only [frequency_zero,zeroMode] using
    diagonal_mode (cutoffGreen_repr zero_lt_one (sq_pos_of_pos hd)) 0

def Dsymbol (r d x : ℝ) := freeHeatSymbol (d^2-r^2) x / cutoffGreenSymbol (d^2) x

theorem Dsymbol_pos (r : ℝ) (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    0 < Dsymbol r d x :=
  div_pos (freeHeatSymbol_pos _ _) (cutoffGreenSymbol_pos (sq_pos_of_pos hd) hx)

/-- Removing the two half-heat factors leaves at least d²/2 heat time. -/
theorem Dsymbol_bound (hd : 0 < d) (h : 2*r^2 ≤ d^2) {x : ℝ} (hx : 0 < x) :
    Dsymbol r d x ≤ 2/d^2 := by
  have ht := half_pos (sq_pos_of_pos hd)
  have hk := cutoffGreenSymbol_pos ht hx
  have hh : freeHeatSymbol (d^2-r^2) x ≤ freeHeatSymbol (d^2/2) x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [h]) hx.le)
  have hg : cutoffGreenSymbol (d^2/2) x ≤ cutoffGreenSymbol (d^2) x := by
    apply div_le_div_of_nonneg_right _ hx.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ht]) hx.le)
  calc
    _ ≤ freeHeatSymbol (d^2/2) x / cutoffGreenSymbol (d^2/2) x :=
      (div_le_div_of_nonneg_right hh (hk.le.trans hg)).trans
        (div_le_div_of_nonneg_left (freeHeatSymbol_pos _ _).le hk hg)
    _ = correctionSymbol (d^2/2) x := by
      rw [div_eq_iff hk.ne',mul_comm,cutoffGreenSymbol_mul_correctionSymbol ht hx]
    _ ≤ (d^2/2)⁻¹ := correctionSymbol_le_inv_time ht hx
    _ = _ := by rw [inv_div]

theorem Dsymbol_sandwich (r : ℝ) (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    freeHeatSymbol (r^2/2) x * Dsymbol r d x * freeHeatSymbol (r^2/2) x =
      correctionSymbol (d^2) x := by
  have hg := sq_pos_of_pos hd
  rw [Dsymbol,← mul_div_assoc,div_mul_eq_mul_div,div_eq_iff (cutoffGreenSymbol_pos hg hx).ne',
    mul_comm (correctionSymbol _ _),cutoffGreenSymbol_mul_correctionSymbol hg hx]
  simp only [freeHeatSymbol,← Real.exp_add]
  congr 1
  ring

private theorem symbol_norm (hd : 0 < d) (h : 2*r^2 ≤ d^2) (k : Grid 4) :
    ‖(Dsymbol r d (massiveFrequency 1 k) : ℂ)‖ ≤ 2/d^2 := by
  have hx := massiveFrequency_pos zero_lt_one k
  rw [Complex.norm_real,Real.norm_of_nonneg (Dsymbol_pos _ hd hx).le]
  exact Dsymbol_bound hd h hx

def Dzero (r d : ℝ) (hd : 0 < d) (h : 2*r^2 ≤ d^2) : Operator :=
  torusFourierMultiplier _ (by positivity : 0 ≤ 2/d^2) (symbol_norm hd h)

theorem Dzero_norm (hd : 0 < d) (h : 2*r^2 ≤ d^2) : ‖Dzero r d hd h‖ ≤ 2/d^2 :=
  torusFourierMultiplier_norm_le _ _ _

theorem Dzero_repr (hd : 0 < d) (h : 2*r^2 ≤ d^2) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (Dzero r d hd h u) k =
      (Dsymbol r d (massiveFrequency 1 k) : ℂ) * (torusOperatorFourierBasis 1).repr u k :=
  torusFourierMultiplier_repr _ _ _ u k

theorem Dzero_inner (hd : 0 < d) (h : 2*r^2 ≤ d^2) (u v : UnitTorusL2) :
    ⟪u,Dzero r d hd h v⟫_ℂ = ⟪Dzero r d hd h u,v⟫_ℂ :=
  diagonal_symm (Dzero_repr hd h) u v

theorem Dzero_selfAdjoint (hd : 0 < d) (h : 2*r^2 ≤ d^2) : IsSelfAdjoint (Dzero r d hd h) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v => (Dzero_inner hd h u v).symm

theorem Dzero_real (hd : 0 < d) (h : 2*r^2 ≤ d^2) (u : UnitTorusL2) :
    (⟪Dzero r d hd h u,u⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,Dzero_inner hd h]

theorem sandwich (hr : 0 < r) (hd : 0 < d) (h : 2*r^2 ≤ d^2) :
    Phalf r hr * Dzero r d hd h * Phalf r hr =
      freeCorrection 1 (d^2) zero_lt_one (sq_pos_of_pos hd) := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,Phalf_repr,
    Dzero_repr,Phalf_repr,freeCorrection_repr,← mul_assoc,← mul_assoc,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,Dsymbol_sandwich r hd (massiveFrequency_pos zero_lt_one k)]


/-- A scalar damping sandwiched between the two half-heat factors. -/
theorem sandwich_scalar (hr : 0 < r) (a : ℝ) :
    Phalf r hr * scalarStep a * Phalf r hr =
      scalarStep a * massiveHeat 1 (r^2) (sq_pos_of_pos hr) := by
  rw [← Phalf_square hr]
  ext u : 1
  simp only [scalarStep,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_neg,map_smul]

/-- Observable data with all deterministic free multipliers specified.
Here b stands for βN. The supplied X is the symmetrized heat sandwich
on the whole ambient kernel space. -/
def heatData (n : ℕ) (b r d z : ℝ) (hr : 0 < r) (hd : 0 < d) (h : 2*r^2 ≤ d^2)
    (hz : 0 < z) (X : Fourier → Operator) (hX : ∀ x u, (⟪X x u,u⟫_ℂ).im = 0)
    (C : ℝ) (hC : 0 ≤ C) (hLip : ∀ x y, ‖X x-X y‖ ≤ C * dist x y) : Data where
  n := n
  b := b
  r := r
  K := cutoffGreenSymbol (d^2) 1
  m := z/d^2
  mpos := by positivity
  e := zeroMode
  unit := zeroMode_unit
  P := Phalf r hr
  Pself := Phalf_inner hr zeroMode
  heat := Phalf_heat hr
  D₀ := Dzero r d hd h
  realD := Dzero_real hd h
  X := X
  realX := hX
  C := C
  Cpos := hC
  smooth := hLip

section Data
variable (n : ℕ) (b r d z : ℝ) (hr : 0 < r) (hd : 0 < d) (h : 2*r^2 ≤ d^2)
    (hz : 0 < z) (X : Fourier → Operator) (hX : ∀ x u, (⟪X x u,u⟫_ℂ).im = 0)
    (C : ℝ) (hC : 0 ≤ C) (hLip : ∀ x y, ‖X x-X y‖ ≤ C * dist x y)

local notation "p" => heatData n b r d z hr hd h hz X hX C hC hLip

theorem heatData_K : (p).K = 1 - Real.exp (-(d^2)) := by
  simp only [heatData,cutoffGreenSymbol,freeHeatSymbol,mul_one,div_one]

theorem heatData_massNorm : ‖(p).D₀‖ ≤ 2/d^2 := Dzero_norm hd h

theorem heatData_localStep : localStep p =
    scalarStep (z/d^2) * massiveHeat 1 (r^2) (sq_pos_of_pos hr) :=
  sandwich_scalar hr _

/-- This is precisely L_d(I) − i j z d⁻² P in formula (mp). -/
theorem heatData_perturb (j : ℕ) : (p).P * (p).W j * (p).P =
    freeCorrection 1 (d^2) zero_lt_one (sq_pos_of_pos hd) +
      scalarStep ((j : ℝ)*(z/d^2)) * massiveHeat 1 (r^2) (sq_pos_of_pos hr) := by
  have hw : (p).W j = Dzero r d hd h + scalarStep ((j : ℝ)*(z/d^2)) := by
    rw [Data.W,sub_eq_add_neg]
    rfl
  change Phalf r hr * (p).W j * Phalf r hr = _
  rw [hw,mul_add,add_mul,sandwich hr hd h,sandwich_scalar]

end Data

open Filter in
/-- The required half-time separation is automatic on large scales. -/
theorem separated {b β : ℝ} (h : β < b) :
    ∀ᶠ j in atTop, 2 * Real.exp (-b*scale j)^2 ≤ Real.exp (-β*scale j)^2 := by
  have hp : 0 < 2*(b-β) := by linarith only [h]
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (1/(2*(b-β))))] with j hj
  have he : 2 ≤ Real.exp (2*(b-β)*scale j) := by
    rw [div_le_iff₀ hp] at hj
    linarith only [hj,Real.add_one_le_exp (2*(b-β)*scale j)]
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

end Critical.Readout


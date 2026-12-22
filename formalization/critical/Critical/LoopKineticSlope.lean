import Critical.LoopJetMatrix

/-! Directional derivatives of the cutoff Green symbol with heat
time held fixed. No symmetry of the direction is required. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

def slope (τ a d : ℝ) :=
  (τ * freeHeatSymbol τ a - cutoffGreenSymbol τ a) * (d/a)

def tangent (H : KineticMatrix) (k : I) := matrixForm H (periodicFrequency 1 k)

def response (τ : ℝ) (Q H : KineticMatrix) (k : I) :=
  slope τ (matrixSymbol Q k) (tangent H k)

theorem symbol_add (Q H : KineticMatrix) (k : I) (t : ℝ) :
    matrixSymbol (Q+t • H) k = matrixSymbol Q k + t * tangent H k := by
  simp only [matrixSymbol,tangent,matrixForm,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,add_assoc]

theorem tangent_bound (hR : 0 ≤ R) (hH : ∀ i j, |H i j| ≤ R) (k : I) :
    |tangent H k| ≤ 4*R*massiveFrequency 1 k := by
  have hh := matrixForm_change (G := H) (H := 0) hR
    (by simpa using hH) (periodicFrequency 1 k)
  simp only [matrixForm,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem lower (hQ : matrixCube Q (1/8)) (k : I) :
    massiveFrequency 1 k / 2 ≤ matrixSymbol Q k := by
  have hh := (hQ.elliptic (periodicFrequency 1 k)).1
  unfold matrixSymbol massiveFrequency
  linarith only [hh]

theorem symbol_pos (hQ : matrixCube Q (1/8)) (k : I) : 0 < matrixSymbol Q k :=
  (half_pos (massiveFrequency_pos zero_lt_one k)).trans_le (lower hQ k)

theorem heat_le (τ : ℝ) (ha : 0 < a) :
    τ * freeHeatSymbol τ a ≤ cutoffGreenSymbol τ a := by
  rw [cutoffGreenSymbol,le_div_iff₀ ha,freeHeatSymbol,neg_mul,Real.exp_neg,
    mul_right_comm,← div_eq_mul_inv,le_sub_iff_add_le,← one_div,← add_div,
    div_le_iff₀ (Real.exp_pos _),one_mul]
  exact Real.add_one_le_exp _

theorem ratio_bound (ha : 0 < a) (hh : b/2 ≤ a) (hr : 0 ≤ R) (hd : |d| ≤ 4*R*b) :
    |d/a| ≤ 8*R := by
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  linarith only [hd,mul_le_mul_of_nonneg_left hh hr]

theorem slope_bound (ht : 0 < τ) (ha : 0 < a)
    (hh : b/2 ≤ a) (hr : 0 ≤ R) (hd : |d| ≤ 4*R*b) :
    |slope τ a d| ≤ 8*R * cutoffGreenSymbol τ a := by
  rw [slope,abs_mul,mul_comm,abs_of_nonpos (sub_nonpos.mpr (heat_le τ ha))]
  have hh' : 0 < freeHeatSymbol τ a := Real.exp_pos _
  exact mul_le_mul (ratio_bound ha hh hr hd)
    (by linarith only [mul_pos ht hh']) (by linarith only [heat_le τ ha]) (by positivity)

theorem response_deriv (τ t : ℝ) (Q H : KineticMatrix) (k : I)
    (hp : 0 < matrixSymbol (Q+t • H) k) :
    HasDerivAt (fun s => cutoffGreenSymbol τ (matrixSymbol (Q+s • H) k))
      (response τ (Q+t • H) H k) t := by
  have hv : HasDerivAt (fun s => matrixSymbol (Q+s • H) k) (tangent H k) t := by
    simp_rw [symbol_add]
    simpa using ((hasDerivAt_id' t).mul_const (tangent H k)).const_add (matrixSymbol Q k)
  have he := ((hv.const_mul (-τ)).exp.const_sub 1).div hv hp.ne'
  convert he using 1
  unfold response slope cutoffGreenSymbol freeHeatSymbol
  field_simp
  ring

end Critical.TwoLoop.Return.Kinetic

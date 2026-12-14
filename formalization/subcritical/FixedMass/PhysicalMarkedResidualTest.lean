import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.PhysicalNonlinearInnerHeat

/-! The two literal positive-time heat kernels give the test for the
marked source at the larger observation radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedResidualTest {s : ℝ} (hs : 0 < s) (r : ℝ) (y : UnitTorus) :
    C(UnitTorus × UnitTorus, ℝ) :=
  ⟨fun p => r^4*compactTorusHeat4 1 s (-p.1)*compactTorusHeat4 1 s (y-p.2),
    (continuous_const.mul ((uvCompactTorusHeat4_continuous hs).comp continuous_fst.neg)).mul
      ((uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_snd))⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedResidualTest_bound {α : ℝ} (hα : 0 < α) (hα' : 2*α < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {r ρ : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r) (hρ : 0 < ρ),
      r ≤ 1/2 → ∀ (hρr : ρ ≤ r/2),
      let hs : 0 < α*(r^2-ρ^2) := mul_pos hα (sub_pos.mpr
        (pow_lt_pow_left₀ (lt_of_le_of_lt hρr (half_lt_self hr)) hρ.le (by decide)))
      ∀ y x z : UnitTorus, ‖physicalMarkedResidualTest hs r y (x,z)‖ ≤ B/r^4*coarsePolynomialWeight r x := by
  obtain ⟨C,hC,hHeat⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window (half_pos hα) hα
  let D := C*Real.exp (2*α)*(16:ℝ)^16
  let B := D*C+1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro r ρ _ hr hρ hr₁ hρr hs y x z
  let t := α*(1-(ρ/r)^2)
  have htEq : α*(r^2-ρ^2) = r^2*t := by
    dsimp only [t]
    field_simp [hr.ne'] <;> ring
  have hq : 0 ≤ ρ/r := div_nonneg hρ.le hr.le
  have hq' : ρ/r ≤ 1/2 := (div_le_iff₀ hr).2 (by linarith only [hρr])
  have htBand : t ∈ Icc (α/2) α := by
    have h := pow_le_pow_left₀ hq hq' 2
    have hprod := mul_le_mul_of_nonneg_left h hα.le
    have h₀ := mul_nonneg hα.le (sq_nonneg (ρ/r))
    constructor <;> dsimp only [t] <;> nlinarith only [hprod,h₀,hα]
  let e := torusUVDilation 1 r
  have hL : 2*Real.sqrt α ≤ 1/r := by
    have hα₁ : α ≤ 1 := by linarith only [hα']
    have hS : Real.sqrt α ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα₁
    apply (le_div_iff₀ hr).2
    nlinarith only [mul_le_mul_of_nonneg_right hS hr.le,hr₁]
  have hPoint (u : UnitTorus) :
      r^4*compactTorusHeat4 1 (α*(r^2-ρ^2)) u ≤ C*Real.exp (-((‖u‖/r)^2/(8*α))) := by
    let x := e.symm u
    have hux : e x = u := e.apply_symm_apply _
    have hNorm : ‖x‖ = ‖u‖/r := by
      apply (eq_div_iff hr.ne').2
      rw [← hux,norm_torusUVDilation_unit hr,mul_comm]
    have h := hHeat (t := t) hL htBand x
    rw [hNorm] at h
    calc
      _ = r^4*(r⁻¹^4*compactTorusHeat4 (1/r) t x) := by rw [htEq,← hux,torusUVDilation_heat hr]
      _ = compactTorusHeat4 (1/r) t x := by rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]
      _ ≤ _ := h
  have hWeight {d : ℝ} (hd : 0 ≤ d) :
      C*Real.exp (-(d^2/(8*α))) ≤ D*((1+d)^16)⁻¹ := by
    have hExp : Real.exp (-(d^2/(8*α))) ≤ Real.exp (2*α)*Real.exp (-d) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : d-2*α ≤ d^2/(8*α) := (le_div_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg (d-4*α)])
      linarith only [h]
    have hOne : 1+d ≤ 16*Real.exp (d/16) := by linarith only [Real.add_one_le_exp (d/16)]
    have hPow := pow_le_pow_left₀ (show 0 ≤ 1+d by positivity) hOne 16
    rw [mul_pow,← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(d/16) = d by push_cast; ring] at hPow
    have hPoly : Real.exp (-d) ≤ (16:ℝ)^16*((1+d)^16)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).2
      rw [Real.exp_neg,← div_eq_inv_mul]
      exact (div_le_iff₀ (Real.exp_pos _)).2 hPow
    exact ((mul_le_mul_of_nonneg_left hExp hC).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hPoly (Real.exp_nonneg _)) hC)).trans_eq (by dsimp only [D]; ring)
  have hFirst : r^4*compactTorusHeat4 1 (α*(r^2-ρ^2)) (-x) ≤ D*coarsePolynomialWeight r x := by
    have h := (hPoint (-x)).trans (hWeight (div_nonneg (norm_nonneg _) hr.le))
    rw [norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (physicalNonlinearWeight_le_coarsePolynomialWeight hr x) hD)
  have hSecond : compactTorusHeat4 1 (α*(r^2-ρ^2)) (y-z) ≤ C/r^4 := by
    apply (le_div_iff₀ (pow_pos hr 4)).2
    rw [mul_comm]
    exact (hPoint (y-z)).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  change ‖r^4*compactTorusHeat4 1 (α*(r^2-ρ^2)) (-x)*compactTorusHeat4 1 (α*(r^2-ρ^2)) (y-z)‖ ≤ _
  have hHeat₀ (u : UnitTorus) : 0 ≤ compactTorusHeat4 1 (α*(r^2-ρ^2)) u := periodHeat4Real_nonneg _ _ _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr.le 4) (hHeat₀ (-x))) (hHeat₀ (y-z)))]
  have hFirst₀ : 0 ≤ r^4*compactTorusHeat4 1 (α*(r^2-ρ^2)) (-x) :=
    mul_nonneg (pow_nonneg hr.le 4) (hHeat₀ (-x))
  refine (mul_le_mul hFirst hSecond (hHeat₀ (y-z)) (hFirst₀.trans hFirst)).trans ?_
  have hW : 0 ≤ coarsePolynomialWeight r x := by unfold coarsePolynomialWeight; positivity
  calc
    _ = (D*C/r^4)*coarsePolynomialWeight r x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (pow_nonneg hr.le 4)) hW

end FixedMass

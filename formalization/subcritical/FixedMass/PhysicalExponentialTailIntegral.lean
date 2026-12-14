import FixedMass.PhysicalKernelCellPairing

/-! Four-dimensional volume factors for exponential separation tails
on the unit torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev unitHaar : Measure UnitTorus := volume

set_option maxHeartbeats 850000

theorem exists_unitHaar_lintegral_exp_distance_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ x : UnitTorus,
      (∫⁻ y, ENNReal.ofReal (Real.exp (-β * (dist x y / r))) ∂unitHaar) ≤
        ENNReal.ofReal (C * r ^ 4) := by
  let w (n : ℕ) := (2 * ((n : ℝ) + 1)) ^ 4 * Real.exp (-β * n)
  have hw (n : ℕ) : 0 ≤ w n := by dsimp only [w]; positivity
  have hSum : Summable w := by
    have h := (summable_nat_add_iff (f := fun n : ℕ ↦
      (n : ℝ)^4 * Real.exp (-β*n)) 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 4 hβ)
    convert h.mul_left (16 * Real.exp β) using 1
    ext n
    simp only [w,Nat.cast_add,Nat.cast_one]
    rw [show -β*((n:ℝ)+1) = -β*n + -β by ring,Real.exp_add]
    rw [show (16 * Real.exp β)*(((n:ℝ)+1)^4 * (Real.exp (-β*n) * Real.exp (-β))) =
      16*((n:ℝ)+1)^4*Real.exp (-β*n)*(Real.exp β*Real.exp (-β)) by ring,
      ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    ring
  refine ⟨∑' n, w n,tsum_nonneg hw,?_⟩
  intro r hr x
  let B (n : ℕ) := Metric.closedBall x (((n : ℝ)+1)*r)
  let f (n : ℕ) (y : UnitTorus) := (B n).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-β*n))) y
  have hB (n : ℕ) : MeasurableSet (B n) := Metric.isClosed_closedBall.measurableSet
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hB n)
  have hCover (y : UnitTorus) : ENNReal.ofReal (Real.exp (-β*(dist x y/r))) ≤ ∑' n, f n y := by
    let n := ⌊dist x y/r⌋₊
    have hn : (n : ℝ) ≤ dist x y/r := Nat.floor_le (div_nonneg dist_nonneg hr.le)
    have hBn : y ∈ B n := by
      apply Metric.mem_closedBall.mpr
      rw [dist_comm]
      exact (div_le_iff₀ hr).mp (Nat.lt_floor_add_one (dist x y/r)).le
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hβ.le))
    have hPoint : ENNReal.ofReal (Real.exp (-β*(dist x y/r))) ≤ f n y := by
      dsimp only [f]
      rw [indicator_of_mem hBn]
      exact ENNReal.ofReal_le_ofReal hExp
    exact hPoint.trans (ENNReal.le_tsum n)
  refine (lintegral_mono hCover).trans ?_
  rw [lintegral_tsum (fun n ↦ (hf n).aemeasurable), ← hSum.tsum_mul_right (r ^ 4),
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hw n) (by positivity)) (hSum.mul_right (r^4))]
  refine ENNReal.tsum_le_tsum (fun n ↦ ?_)
  dsimp only [f]
  rw [lintegral_indicator_const (hB n)]
  have hBound : unitHaar (B n) ≤ ENNReal.ofReal ((2*(((n:ℝ)+1)*r))^4) :=
    unitTorus_volume_closedBall_le x (by positivity)
  refine (mul_le_mul_of_nonneg_left hBound (zero_le _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  dsimp only [w]
  ring

theorem exists_unitHaar_lintegral_exp_distance_tail_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r) (x : UnitTorus) (b : ℝ),
      (∫⁻ y in (Metric.closedBall x (b*r))ᶜ,
        ENNReal.ofReal (Real.exp (-β * (dist x y / r))) ∂unitHaar) ≤
      ENNReal.ofReal (C * r ^ 4 * Real.exp (-(β/2) * b)) := by
  obtain ⟨C,hC,h⟩ := exists_unitHaar_lintegral_exp_distance_le (half_pos hβ)
  refine ⟨C,hC,?_⟩
  intro r hr x b
  let E := (Metric.closedBall x (b*r))ᶜ
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet.compl
  let μ := unitHaar.restrict E
  let f (y : UnitTorus) := ENNReal.ofReal (Real.exp (-(β/2)*(dist x y/r)))
  let k := ENNReal.ofReal (Real.exp (-(β/2)*b))
  have hf : Measurable f :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const.dist continuous_id).div_const r))).measurable
  have hPoint : ∀ᵐ y ∂μ, ENNReal.ofReal (Real.exp (-β*(dist x y/r))) ≤ k * f y := by
    filter_upwards [ae_restrict_mem (μ := unitHaar) hE] with y hy
    have hFar : b ≤ dist x y/r := by
      refine (le_div_iff₀ hr).2 ?_
      rw [dist_comm]
      exact (lt_of_not_ge (fun h ↦ hy (Metric.mem_closedBall.mpr h))).le
    dsimp only [k,f]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    have hβ₀ : 0 ≤ β/2 := by positivity
    have hProd := mul_le_mul_of_nonneg_left hFar hβ₀
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hProd]))
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_const_mul k hf]
  refine (mul_le_mul_of_nonneg_left ((lintegral_mono' (Measure.restrict_le_self (s := E)) (le_refl f)).trans
    (h hr x)) (zero_le _)).trans_eq ?_
  dsimp only [k]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]

end FixedMass

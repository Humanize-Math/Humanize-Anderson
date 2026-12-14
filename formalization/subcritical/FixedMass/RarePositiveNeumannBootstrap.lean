import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The two-space positive Neumann iteration used for the L⁴ upgrade
in the limiting form-domain argument. -/

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000

private def rareNeumannPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (F : E) : ℕ → E
  | 0 => 0
  | n+1 => F+T (rareNeumannPartial T F n)

private theorem rareNeumannPartial_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (F : E) (n : ℕ) :
    rareNeumannPartial T F n = ∑ i ∈ Finset.range n, (T^i) F := by
  induction n with
  | zero => simp [rareNeumannPartial]
  | succ n ih =>
    change F+T (rareNeumannPartial T F n) = _
    rw [ih,map_sum,Finset.sum_range_succ']
    simp only [pow_zero,ContinuousLinearMap.one_apply,pow_succ',ContinuousLinearMap.mul_apply,add_comm]

private theorem rareNorm_clm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (F : E) (n : ℕ) : ‖(T^n) F‖ ≤ ‖T‖^n*‖F‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,pow_succ',mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private theorem tendsto_rareNeumannPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : ‖T‖ < 1) (F : E) :
    Tendsto (rareNeumannPartial T F) atTop (𝓝 (∑' i : ℕ, (T^i) F)) := by
  have h := (summable_geometric_of_norm_lt_one (show ‖‖T‖‖ < 1 by
    rw [Real.norm_of_nonneg (norm_nonneg T)]
    exact hT)).mul_right ‖F‖
  have hs : Summable (fun n : ℕ => (T^n) F) :=
    Summable.of_norm_bounded _ h (rareNorm_clm_pow_apply_le T F)
  exact hs.hasSum.tendsto_sum_nat.congr' (.of_forall fun n => (rareNeumannPartial_eq_sum T F n).symm)

private theorem tendsto_rareNeumannRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : ‖T‖ < 1) (u : E) : Tendsto (fun n : ℕ => (T^n) u) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT).mul_const ‖u‖)
  rw [zero_mul] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall (rareNorm_clm_pow_apply_le T u)) h

theorem memLp_of_positive_Neumann_bootstrap {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Tp : Lp ℝ p ν →L[ℝ] Lp ℝ p ν) (Tq : Lp ℝ q ν →L[ℝ] Lp ℝ q ν)
    (hTp : ‖Tp‖ < 1) (hTq : ‖Tq‖ < 1) (hMono : Monotone Tp)
    (hSame : ∀ (v : Lp ℝ p ν) (w : Lp ℝ q ν), ⇑v =ᵐ[ν] ⇑w → ⇑(Tp v) =ᵐ[ν] ⇑(Tq w))
    (Fp : Lp ℝ p ν) (Fq : Lp ℝ q ν) (hF : ⇑Fp =ᵐ[ν] ⇑Fq)
    (u : Lp ℝ p ν) (hu₀ : 0 ≤ u) (hu : u ≤ Fp+Tp u) :
    MemLp (⇑u) q ν := by
  let U := rareNeumannPartial Tp Fp
  let V := rareNeumannPartial Tq Fq
  let Gp := ∑' i : ℕ, (Tp^i) Fp
  let Gq := ∑' i : ℕ, (Tq^i) Fq
  have hP : Tendsto U atTop (𝓝 Gp) := tendsto_rareNeumannPartial Tp hTp Fp
  have hQ : Tendsto V atTop (𝓝 Gq) := tendsto_rareNeumannPartial Tq hTq Fq
  have hCompat (n : ℕ) : ⇑(U n) =ᵐ[ν] ⇑(V n) := by
    induction n with
    | zero => exact (Lp.coeFn_zero ℝ p ν).trans (Lp.coeFn_zero ℝ q ν).symm
    | succ n ih =>
      change ⇑(Fp+Tp (U n)) =ᵐ[ν] ⇑(Fq+Tq (V n))
      filter_upwards [Lp.coeFn_add Fp (Tp (U n)),Lp.coeFn_add Fq (Tq (V n)),hF,hSame _ _ ih]
        with x hp hq hx hy
      rw [hp,hq,Pi.add_apply,Pi.add_apply,hx,hy]
  have hP' : TendstoInMeasure ν (fun n => ⇑(U n)) atTop ⇑Gp := tendstoInMeasure_of_tendsto_Lp hP
  have hQ' : TendstoInMeasure ν (fun n => ⇑(U n)) atTop ⇑Gq :=
    TendstoInMeasure.congr (fun n => (hCompat n).symm) Filter.EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp hQ)
  have hG := tendstoInMeasure_ae_unique hP' hQ'
  have hR : Tendsto (fun n : ℕ => (Tp^n) u) atTop (𝓝 0) := tendsto_rareNeumannRemainder Tp hTp u
  have hBound (n : ℕ) : u ≤ U n+(Tp^n) u := by
    induction n with
    | zero => simp [U,rareNeumannPartial]
    | succ n ih =>
      calc
        _ ≤ Fp+Tp u := hu
        _ ≤ Fp+Tp (U n+(Tp^n) u) := add_le_add_left (hMono ih) _
        _ = _ := by
          change Fp+Tp (U n+(Tp^n) u) = (Fp+Tp (U n))+(Tp^(n+1)) u
          rw [map_add,add_assoc,pow_succ',ContinuousLinearMap.mul_apply]
  have hTotal := hP.add hR
  rw [add_zero] at hTotal
  have hUG : u ≤ Gp := ge_of_tendsto' hTotal hBound
  refine (Lp.memLp Gq).norm.mono' (Lp.memLp u).aestronglyMeasurable ?_
  filter_upwards [(Lp.coeFn_nonneg u).mpr hu₀,(Lp.coeFn_le u Gp).mpr hUG,hG] with x hx hy hz
  rw [Real.norm_of_nonneg hx,Real.norm_eq_abs]
  exact (hy.trans_eq hz).trans (le_abs_self _)

end FixedMass

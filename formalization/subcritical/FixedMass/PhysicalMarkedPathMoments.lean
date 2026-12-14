import FixedMass.PhysicalMarkedTimeCentering
import FixedMass.PhysicalNonlinearCenteredPath
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The centered marked path on a finite schedule retains the single
integrated clock mass, plus the sum of the jumps. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Interval

noncomputable section
namespace FixedMass

theorem marked_clock_partition_mass {n : ℕ} (a : Fin (n+1) → ℝ) (ha : Monotone a)
    {T : ℝ} (hT : a (Fin.last n) ≤ T) :
    (∫ s in a (Fin.last n)..T,Real.exp (-(2*(T-s))))+
      ∑ i : Fin n, ∫ s in a i.castSucc..a i.succ,Real.exp (-(2*(T-s))) ≤ 1/2 := by
  let w (s : ℝ) := Real.exp (-(2*(T-s)))
  have hw : Continuous w := Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.sub continuous_id)).neg)
  let F (s : ℝ) := ∫ u in (a 0)..s,w u
  have hEq (u v : ℝ) : (∫ s in u..v,w s) = F v-F u := by
    dsimp only [F]
    have h := intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable (μ := volume) (a 0) u)
      (hw.intervalIntegrable (μ := volume) u v)
    linarith only [h]
  have hStep : (∑ i : Fin n, ∫ s in a i.castSucc..a i.succ,w s) = F (a (Fin.last n))-F (a 0) := by
    calc
      _ = ∑ i : Fin n, (F (a i.succ)-F (a i.castSucc)) := Finset.sum_congr rfl fun i _ => hEq _ _
      _ = _ := sum_fin_successive_sub (fun i => F (a i))
  change (∫ s in a (Fin.last n)..T,w s)+(∑ i : Fin n, ∫ s in a i.castSucc..a i.succ,w s) ≤ _
  rw [hStep]
  calc
    _ = (F T-F (a (Fin.last n)))+(F (a (Fin.last n))-F (a 0)) :=
      congrArg (fun x : ℝ => x+(F (a (Fin.last n))-F (a 0))) (hEq _ _)
    _ = F T-F (a 0) := by ring
    _ = ∫ s in (a 0)..T,w s := (hEq (a 0) T).symm
    _ ≤ _ := integral_Ioc_marked_clock_le_half ((ha (Fin.zero_le _)).trans hT) le_rfl

set_option maxHeartbeats 300000 in
theorem ae_centered_markedPath_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (a : Fin (n+1) → ℝ) {T : ℝ}
    (K : Fin (n+1) → ℝ → Ω → ℝ)
    (hStart : ∀ i, Integrable (K i (a i)) P)
    (hEnd : ∀ i : Fin n, Integrable (K i.castSucc (a i.succ)) P)
    (hILast : Integrable (K (Fin.last n) T) P) :
    let X (i : Fin n) (ω : Ω) := K i.castSucc (a i.succ) ω-K i.castSucc (a i.castSucc) ω
    let Y (i : Fin n) (ω : Ω) := K i.succ (a i.succ) ω-K i.castSucc (a i.succ) ω
    let Xlast (ω : Ω) := K (Fin.last n) T ω-K (Fin.last n) (a (Fin.last n)) ω
    centeredKernelStatistic P (K (Fin.last n) T) =ᵐ[P]
      centeredKernelStatistic P (K 0 (a 0))+centeredKernelStatistic P Xlast+
        ∑ i, (centeredKernelStatistic P (X i)+centeredKernelStatistic P (Y i)) := by
  intro X Y Xlast
  let Z : Option (Fin n) → Ω → ℝ
    | none => Xlast
    | some i => X i+Y i
  have hXI (i : Fin n) : Integrable (X i) P := (hEnd i).sub (hStart i.castSucc)
  have hYI (i : Fin n) : Integrable (Y i) P := (hStart i.succ).sub (hEnd i)
  have hZ (i : Option (Fin n)) : Integrable (Z i) P := by
    cases i with
    | none => exact hILast.sub (hStart (Fin.last n))
    | some i => exact (hXI i).add (hYI i)
  have hStep : ∀ᵐ ω ∂P, K (Fin.last n) T ω-K 0 (a 0) ω = ∑ i,Z i ω := .of_forall fun ω => by
    have hP (i : Fin n) : Z (some i) ω = K i.succ (a i.succ) ω-K i.castSucc (a i.castSucc) ω := by
      dsimp only [Z,X,Y,Pi.add_apply]
      ring
    rw [Fintype.sum_option]
    simp only [hP,Z,Xlast,sum_fin_successive_sub (fun i => K i (a i) ω)]
    ring
  have hCenter := ae_centeredKernelStatistic_finite_increment_sum (K 0 (a 0)) (K (Fin.last n) T)
    Z (hStart 0) hZ hStep
  let U₀ := centeredKernelStatistic P (K 0 (a 0))
  let Ul := centeredKernelStatistic P Xlast
  let C (i : Fin n) := centeredKernelStatistic P (X i)+centeredKernelStatistic P (Y i)
  exact hCenter.mono fun ω hω => by
      have hZEq (i : Fin n) : centeredKernelStatistic P (Z (some i)) ω = C i ω :=
        centeredKernelStatistic_add (hXI i) (hYI i) ω
      rw [Fintype.sum_option] at hω
      simp only [hZEq] at hω
      change centeredKernelStatistic P (K (Fin.last n) T) ω-U₀ ω = Ul ω+∑ i,C i ω at hω
      simp only [Pi.add_apply,Finset.sum_apply]
      dsimp only [U₀,Ul,C,Pi.add_apply] at hω
      exact (sub_eq_iff_eq_add.mp hω).trans (by ring)

set_option maxHeartbeats 700000 in
theorem eLpNorm_centered_markedPath_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (a : Fin (n+1) → ℝ) (ha : Monotone a) {T : ℝ} (hT : a (Fin.last n) ≤ T)
    (K : Fin (n+1) → ℝ → Ω → ℝ) (hK : ∀ i u, Measurable (K i u))
    (hStart : ∀ i, Integrable (K i (a i)) P)
    (hEnd : ∀ i : Fin n, Integrable (K i.castSucc (a i.succ)) P)
    (hILast : Integrable (K (Fin.last n) T) P)
    {p : ℕ} (hp : 0 < p) {B₀ Bf Bj : ℝ} (hB₀ : 0 ≤ B₀) (hBf : 0 ≤ Bf) (hBj : 0 ≤ Bj) :
    let X (i : Fin n) (ω : Ω) := K i.castSucc (a i.succ) ω-K i.castSucc (a i.castSucc) ω
    let Y (i : Fin n) (ω : Ω) := K i.succ (a i.succ) ω-K i.castSucc (a i.succ) ω
    let Xlast (ω : Ω) := K (Fin.last n) T ω-K (Fin.last n) (a (Fin.last n)) ω
    eLpNorm (centeredKernelStatistic P (K 0 (a 0))) p P ≤ ENNReal.ofReal B₀ →
    (∀ i, eLpNorm (centeredKernelStatistic P (X i)) p P ≤
      ENNReal.ofReal ((∫ s in a i.castSucc..a i.succ,Real.exp (-(2*(T-s))))*Bf)) →
    (∀ i, eLpNorm (centeredKernelStatistic P (Y i)) p P ≤ ENNReal.ofReal Bj) →
    eLpNorm (centeredKernelStatistic P Xlast) p P ≤
      ENNReal.ofReal ((∫ s in a (Fin.last n)..T,Real.exp (-(2*(T-s))))*Bf) →
    eLpNorm (centeredKernelStatistic P (K (Fin.last n) T)) p P ≤
      ENNReal.ofReal (B₀+Bf/2+(n:ℝ)*Bj) := by
  intro X Y Xlast h₀ hX hY hLast
  let w (s : ℝ) := Real.exp (-(2*(T-s)))
  have hA (i : Fin n) : a i.castSucc ≤ a i.succ := ha (Nat.le_succ i.val)
  let U₀ := centeredKernelStatistic P (K 0 (a 0))
  let Ul := centeredKernelStatistic P Xlast
  let C (i : Fin n) := centeredKernelStatistic P (X i)+centeredKernelStatistic P (Y i)
  have hE : centeredKernelStatistic P (K (Fin.last n) T) =ᵐ[P] U₀+Ul+∑ i,C i :=
    ae_centered_markedPath_decomposition (P := P) a (T := T) K hStart hEnd hILast
  have hXm (i : Fin n) : Measurable (X i) := (hK i.castSucc (a i.succ)).sub (hK i.castSucc (a i.castSucc))
  have hYm (i : Fin n) : Measurable (Y i) := (hK i.succ (a i.succ)).sub (hK i.castSucc (a i.succ))
  have hCX (i : Fin n) : Measurable (centeredKernelStatistic P (X i)) := (hXm i).sub_const _
  have hCY (i : Fin n) : Measurable (centeredKernelStatistic P (Y i)) := (hYm i).sub_const _
  have hC (i : Fin n) : Measurable (C i) := (hCX i).add (hCY i)
  let c (i : Fin n) := (∫ s in a i.castSucc..a i.succ,w s)*Bf+Bj
  let l := (∫ s in a (Fin.last n)..T,w s)*Bf
  have hClock₀ {u v : ℝ} (h : u ≤ v) : 0 ≤ ∫ s in u..v,w s := by
    rw [intervalIntegral.integral_of_le h]
    exact integral_nonneg (fun _ => Real.exp_nonneg _)
  have hc (i : Fin n) : 0 ≤ c i := add_nonneg (mul_nonneg (hClock₀ (hA i)) hBf) hBj
  have hl : 0 ≤ l := mul_nonneg (hClock₀ hT) hBf
  have hp₁ : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  have hCi (i : Fin n) : eLpNorm (C i) p P ≤ ENNReal.ofReal (c i) :=
    ((eLpNorm_add_le (μ := P) (hCX i).aestronglyMeasurable (hCY i).aestronglyMeasurable hp₁).trans
      (add_le_add (hX i) (hY i))).trans_eq (by rw [← ENNReal.ofReal_add (mul_nonneg (hClock₀ (hA i)) hBf) hBj])
  have hSum : eLpNorm (∑ i,C i) p P ≤ ENNReal.ofReal (∑ i,c i) := by
    refine (eLpNorm_sum_le (μ := P) (s := Finset.univ) (f := C) (fun i _ => (hC i).aestronglyMeasurable) hp₁).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i)]
    exact Finset.sum_le_sum (fun i _ => hCi i)
  have hInit : Measurable U₀ := (hK 0 (a 0)).sub_const _
  have hL : Measurable Ul := ((hK (Fin.last n) T).sub (hK (Fin.last n) (a (Fin.last n)))).sub_const _
  have hSumMeas : Measurable (∑ i,C i) := by
    change Measurable (fun ω => (∑ i,C i) ω)
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun i _ => hC i
  rw [eLpNorm_congr_ae hE]
  refine (eLpNorm_add_le (μ := P) (hInit.add hL).aestronglyMeasurable hSumMeas.aestronglyMeasurable hp₁).trans ?_
  refine (add_le_add ((eLpNorm_add_le (μ := P) hInit.aestronglyMeasurable hL.aestronglyMeasurable hp₁).trans
    (add_le_add h₀ hLast)) hSum).trans ?_
  rw [← ENNReal.ofReal_add hB₀ hl,← ENNReal.ofReal_add (add_nonneg hB₀ hl) (Finset.sum_nonneg fun i _ => hc i)]
  apply ENNReal.ofReal_le_ofReal
  have hClock := mul_le_mul_of_nonneg_right (marked_clock_partition_mass a ha hT) hBf
  dsimp only [l,c]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := add_le_add_right (add_le_add_left hClock B₀) ((n:ℝ)*Bj)
  exact (le_of_eq (by dsimp only [w]; ring)).trans (h.trans_eq (by ring))

end FixedMass

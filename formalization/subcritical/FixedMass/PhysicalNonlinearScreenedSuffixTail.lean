import FixedMass.PhysicalNonlinearCenteredPath
import FixedMass.PhysicalNonlinearGeometricTimes
import FixedMass.NonlinearGeometricFiniteTail

/-! The screened branch of the centered nonlinear remainder on one
physical law. The local interval and jump tails feed the geometric sum. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_measure_physicalOrdinaryScreenedSuffixRemainder_le
    {A : ℝ} (hA : 1 < A) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {c₀ strength : ℝ} (hc₀ : 0 < c₀) (hstrength : 0 < strength) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {ℓ n : ℕ}
      {m r₀ α δ b L z r C J : ℝ}
      (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (hδ : 0 < δ)
      (hL : 1 ≤ L) (hr : 0 < r) (hz : 0 < z) (hz₁ : z ≤ 1) (hC : 0 ≤ C)
      (hz₀ : roughThreshold strength L k₀ ≤ z)
      (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
      (hQ : ∀ i, (q i).radius = screeningRadius r₀ A (i.val+1))
      {μ : Measure (Ω × (Fin (ℓ+n) → UnitTorusCandidate))} [IsProbabilityMeasure μ]
      (a : Fin (n+1) → ℝ) (ha : Monotone a) (hab : a (Fin.last n) ≤ b)
      (hRadius : ∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q (Fin.natAdd ℓ i)).radius^2)
      (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
      (hs : ∀ i, α*cutoffTime r₀ b ≤ s i) (ht : ∀ i, α*cutoffTime r₀ b ≤ t i),
      let η := (r₀*Real.exp b)/r
      let qRel (i : Fin n) := (q (Fin.natAdd ℓ i)).radius/r
      c₀*L^(-(20:ℝ)) ≤ η → η ≤ 1 → screeningRadius r₀ A (ℓ+n)/r ≤ η →
      (∀ i, c₀*L^(-(20:ℝ)) ≤ qRel i) →
      let U' := physicalScreeningSuffixSection m hm U q
      (∀ i : Fin (n+1), ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (a i))) δ ((U' i).operator p)) →
      (∀ i : Fin n, ∀ᵐ p ∂μ, ∀ v ∈ Icc (a i.castSucc) (a i.succ),
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i.castSucc).operator p)) →
      (∀ᵐ p ∂μ, ∀ v ∈ Icc (a (Fin.last n)) b,
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' (Fin.last n)).operator p)) →
      let F := physicalMixedHeatTensorFunctional c f k s t
        (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs i))
        (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht i))
      let V (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
        F (ordinaryEffectivePath hm r₀ (U' i).operator v p)
      let X (i : Fin (n+1)) (u v : ℝ) :=
        centeredKernelStatistic μ (physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα (U' i) u v c f k s t)
      let Y (i : Fin n) := centeredKernelStatistic μ (physicalOrdinaryStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t)
      let T := nonlinearIncrementThreshold C ((1+Real.log L)^(2*k₀)) L z
      (∀ i, μ.real {p | T (qRel i) < |X i.castSucc (a i.castSucc) (a i.succ) p|} ≤ 4*Real.exp (-(J*L*z^2))) →
      (∀ i, μ.real {p | T (qRel i) < |Y i p|} ≤ 4*Real.exp (-(J*L*z^2))) →
      μ.real {p | T η < |X (Fin.last n) (a (Fin.last n)) b p|} ≤ 4*Real.exp (-(J*L*z^2)) →
      let M := (1+|Real.log c₀|+20+|Real.log strength|+1/2)*(1+Real.log L)
      (n:ℝ) ≤ 1+(|Real.log c₀|+20*Real.log L)/Real.log A ∧
      μ.real {p | 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
        (B+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
        < |centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p|} ≤
        ((n:ℝ)+1)*(8*Real.exp (-(J*L*z^2))) := by
  have haLog := Real.log_pos hA
  obtain ⟨B,hB,hSum⟩ := exists_measure_fin_geometric_nonlinear_increments_with_endpoints_abs_gt_le haLog (2*k₀)
  refine ⟨B,hB,?_⟩
  intro Ω I _ _ ℓ n m r₀ α δ b L z r C J hm hr₀ hα hα' hδ hL hr hz hz₁ hC hz₀ U q hQ μ _ a ha hab hRadius
    c f k s t hs ht η qRel hηLow hη₁ hAnchor hScale U' hPost hG hLast F V X Y T hX hY hFinal M
  let η₀ := screeningRadius r₀ A (ℓ+n)/r
  have hη₀ : 0 < η₀ := div_pos (screeningRadius_pos hr₀ (zero_lt_one.trans hA) _) hr
  have hRel (i : Fin n) : qRel i = η₀*Real.exp (-Real.log A*((Fin.rev i).val:ℝ)) := by
    change (q (Fin.natAdd ℓ i)).radius/r = _
    rw [hQ]
    exact screeningRadius_suffix_reverse r₀ (zero_lt_one.trans hA) hr i
  have hq₁ (i : Fin n) : qRel i ≤ 1 := by
    rw [hRel]
    exact (mul_le_of_le_one_right hη₀.le (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr haLog.le) (Nat.cast_nonneg _)))).trans (hAnchor.trans hη₁)
  have hN : (n:ℝ) ≤ 1+(|Real.log c₀|+20*Real.log L)/Real.log A := by
    have hSafe (j : ℕ) (hj : j ∈ Finset.range n) : c₀*L^(-(20:ℝ)) ≤ η₀*Real.exp (-Real.log A*(j:ℝ)) := by
      let i : Fin n := Fin.rev ⟨j,Finset.mem_range.mp hj⟩
      have h := hScale i
      rw [hRel i] at h
      simpa only [i,Fin.rev_rev] using h
    simpa only [Finset.card_range] using
      nonlinear_geometric_schedule_count_le hL hη₀ (hAnchor.trans hη₁) haLog hc₀ (Finset.range n) hSafe
  refine ⟨hN,?_⟩
  have hη₀' : 0 < η := div_pos (mul_pos hr₀ (Real.exp_pos _)) hr
  have hM : 0 ≤ M := by
    dsimp only [M]
    have := Real.log_nonneg hL
    positivity
  let E (_ : Unit) := X (Fin.last n) (a (Fin.last n)) b
  let Z (i : Fin n) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) := X i.castSucc (a i.castSucc) (a i.succ) p + Y i p
  let v := 8*Real.exp (-(J*L*z^2))
  have hV : 0 ≤ v := by dsimp only [v]; positivity
  have hUpper (i : Fin n) : 1+|Real.log (qRel i)|+|Real.log z| ≤ M :=
    nonlinear_schedule_logBudget_le hL hc₀ hstrength (hScale i) (hq₁ i) hk₀ hz₀ hz₁
  have hEnd (_ : Unit) : 0 < η ∧ η ≤ η ∧ 1+|Real.log η|+|Real.log z| ≤ M :=
    ⟨hη₀',le_rfl,nonlinear_schedule_logBudget_le hL hc₀ hstrength hηLow hη₁ hk₀ hz₀ hz₁⟩
  let T' := nonlinearIncrementThreshold (2*C) ((1+Real.log L)^(2*k₀)) L z
  have hT (u : ℝ) : T' u = T u+T u := by dsimp only [T',T,nonlinearIncrementThreshold]; ring
  have hZ (i : Fin n) : μ.real {p | T' (qRel i) < |Z i p|} ≤ v := by
    rw [hT]
    refine (measureReal_abs_add_gt_le (X i.castSucc (a i.castSucc) (a i.succ)) (Y i) _ _).trans ?_
    exact (add_le_add (hX i) (hY i)).trans_eq (by dsimp only [v]; ring)
  have hE (_ : Unit) : μ.real {p | T' η < |X (Fin.last n) (a (Fin.last n)) b p|} ≤ v := by
    have hT₀ : 0 ≤ T η := by
      dsimp only [T,nonlinearIncrementThreshold]
      have := Real.log_nonneg hL
      positivity
    rw [hT]
    refine (measureReal_mono (fun _ hp ↦ (le_add_of_nonneg_right hT₀).trans_lt hp)).trans ?_
    exact hFinal.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _))
  have hAll := hSum (μ := μ) Z E (fun _ : Unit ↦ η) qRel
    hη₀ hAnchor hη₁ hz hL hM (by positivity : 0 ≤ 2*C) hV hRel hUpper hEnd hZ hE
  have hSum' : ∀ᵐ p ∂μ, centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p =
      (∑ i, Z i p)+(∑ j : Unit, E j p) := by
    filter_upwards [ae_centered_physicalOrdinaryMixedHeatTest_suffix_telescope hm hr₀ hα hα' hδ U q a ha hab hRadius
      c f k s t hs ht hPost hG hLast] with p hp
    calc
      _ = X (Fin.last n) (a (Fin.last n)) b p+(∑ i, Z i p) := hp
      _ = _ := by
        rw [Fintype.sum_unique (fun j : Unit ↦ E j p)]
        exact add_comm _ _
  let bound := 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
    (B+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
  have hEvents : {p | bound < |centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p|} =ᵐ[μ]
      {p | bound < |(∑ i, Z i p)+(∑ j : Unit, E j p)|} := by
    filter_upwards [hSum'] with p hp
    change (bound < |centeredKernelStatistic μ (V (Fin.last n) b) p-centeredKernelStatistic μ (V 0 (a 0)) p|) =
      (bound < |(∑ i, Z i p)+(∑ j : Unit, E j p)|)
    rw [hp]
  rw [measureReal_congr hEvents]
  simpa only [Fintype.card_unit,Nat.cast_one,mul_one,v,bound] using hAll

end FixedMass

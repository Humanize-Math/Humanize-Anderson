import FixedMass.PhysicalMarkedTestedFlow
import FixedMass.PhysicalNonlinearSameSample

/-! The fixed-heat marked test telescopes through the same physical
prefixes and the actual last-jump source cells. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Interval

noncomputable section
namespace FixedMass

local instance physicalMarkedSameSampleUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedStageJumpTest {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {n : ℕ}
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (p : Ω × (Fin n → UnitTorusCandidate)) : ℝ :=
  let ρ := (q i).radius
  let hρ := (q i).radius_pos
  let Q := physicalMarkedLastJumpKernel hm hρ (mul_pos hα (sq_pos_of_pos hρ))
    (physicalScreeningPrefixSection m hm U (physicalStagePrefix q i))
    (physicalScreeningOnProduct m hm U (physicalStagePrefix q i))
  physicalKernelSourceCellPairing (fun z => (Q z).re)
    (physicalResidualTensorTest c f k s t (α*ρ^2)) univ (screeningPrefixView i.isLt p)

theorem measurable_physicalMarkedStageJumpTest {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {n : ℕ}
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n) (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) :
    Measurable (physicalMarkedStageJumpTest hm hα U q i c f k s t) := by
  let ρ := (q i).radius
  let hρ := (q i).radius_pos
  let hθ := mul_pos hα (sq_pos_of_pos hρ)
  let U₀ := physicalScreeningPrefixSection m hm U (physicalStagePrefix q i)
  let U₁ := physicalScreeningOnProduct m hm U (physicalStagePrefix q i)
  let Q := physicalMarkedLastJumpKernel hm hρ hθ U₀ U₁
  exact (measurable_physicalKernelSourceCellPairing (fun z => (Q z).re)
    (Complex.continuous_re.measurable.comp (measurable_physicalMarkedLastJumpKernel hm hρ hθ U₀ U₁))
    (physicalResidualTensorTest c f k s t (α*ρ^2)) univ).comp (measurable_screeningPrefixView i.isLt)

set_option maxHeartbeats 1300000 in
theorem physicalMarkedStageJumpTest_eq_operator {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {n : ℕ}
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n) (v : ℝ) (hv : cutoffTime r₀ v = (q i).radius^2)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ v ≤ s i) (ht : ∀ i, α*cutoffTime r₀ v ≤ t i)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    let J (j : Fin (n+1)) := effectiveMarked (cutoffGreenLog m hm r₀ v)
      (physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ j.isLt) p)
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun i => (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (hs i))
      (fun i => (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (ht i))
    physicalMarkedStageJumpTest hm hα U q i c f k s t p = F (J i.succ)-F (J i.castSucc) := by
  intro J F
  let hρ := (q i).radius_pos
  let U₀ := physicalScreeningPrefixSection m hm U (physicalStagePrefix q i)
  let U₁ := physicalScreeningOnProduct m hm U (physicalStagePrefix q i)
  let p' := screeningPrefixView i.isLt p
  have hs' (j : I) : α*(q i).radius^2 ≤ s j := by simpa only [hv] using hs j
  have ht' (j : I) : α*(q i).radius^2 ≤ t j := by simpa only [hv] using ht j
  have h := physicalMarkedLastJumpSourceCell_tensor_eq_tested_operator
    hm hρ hα U₀ U₁ p' c f k s t hs' ht'
  change physicalMarkedStageJumpTest hm hα U q i c f k s t p =
    F (effectiveMarked (cutoffGreen m ((q i).radius^2) hm (pow_pos hρ 2)) (U₁.operator p') -
       effectiveMarked (cutoffGreen m ((q i).radius^2) hm (pow_pos hρ 2)) (U₀.operator p')) at h
  rw [h,F.map_sub]
  dsimp only [J]
  rw [physicalScreeningPrefixOperator_post m hm U q i p,physicalScreeningPrefixOperator_pre m hm U q i p]
  rw [cutoffGreenLog,hv,cutoffGreenPath_of_pos hm (sq_pos_of_pos hρ)]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem physicalMarkedMixedHeatTest_suffix_endpoint_telescope
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {ℓ n : ℕ} {m r₀ α b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
    (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate))
    (a : Fin (n+1) → ℝ) (ha : Monotone a) (hab : a (Fin.last n) ≤ b)
    (hRadius : ∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q (Fin.natAdd ℓ i)).radius^2)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ b ≤ s i) (ht : ∀ i, α*cutoffTime r₀ b ≤ t i) :
    let U' := physicalScreeningSuffixSection m hm U q
    let J (i : Fin (n+1)) (v : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ v) ((U' i).operator p)
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun i => (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs i))
      (fun i => (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht i))
    let X (i : Fin (n+1)) (u v : ℝ) := F (J i v)-F (J i u)
    F (J (Fin.last n) b)-F (J 0 (a 0)) =
      X (Fin.last n) (a (Fin.last n)) b +
      ∑ i : Fin n, (X i.castSucc (a i.castSucc) (a i.succ) +
        physicalMarkedStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t p) := by
  intro U' J F X
  have hUp (i : Fin n) : α*cutoffTime r₀ (a i.succ) ≤ α*cutoffTime r₀ b :=
    mul_le_mul_of_nonneg_left (monotone_cutoffTime r₀ ((ha (Fin.le_last _)).trans hab)) hα.le
  have hJump (i : Fin n) : physicalMarkedStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t p =
      F (J i.succ (a i.succ))-F (J i.castSucc (a i.succ)) := by
    have h := physicalMarkedStageJumpTest_eq_operator hm hr₀ hα U q (Fin.natAdd ℓ i) (a i.succ) (hRadius i)
      c f k s t (fun j => (hUp i).trans (hs j)) (fun j => (hUp i).trans (ht j)) p
    simpa only [J,U',physicalScreeningSuffixSection,physicalScreeningOnSchedulePrefix_operator,Nat.add_succ] using h
  have hInc (i : Fin n) : X i.castSucc (a i.castSucc) (a i.succ) +
      physicalMarkedStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t p =
      F (J i.succ (a i.succ))-F (J i.castSucc (a i.castSucc)) := by
    rw [hJump]
    dsimp only [X]
    abel
  simp_rw [hInc,sum_fin_successive_sub (fun i => F (J i (a i)))]
  dsimp only [X]
  abel

theorem centeredKernelStatistic_finite_increment_sum_of_forall
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    (A B : Ω → ℝ) (Y : I → Ω → ℝ) (hA : Integrable A μ) (hY : ∀ i, Integrable (Y i) μ)
    (h : ∀ p, B p-A p = ∑ i,Y i p) (p : Ω) :
    centeredKernelStatistic μ B p-centeredKernelStatistic μ A p =
      ∑ i,centeredKernelStatistic μ (Y i) p := by
  have hEq : B = fun p => A p+∑ i,Y i p := by
    funext p
    linarith only [h p]
  have hSum : Integrable (fun p => ∑ i,Y i p) μ := integrable_finset_sum _ (fun i _ => hY i)
  have hI : (∫ p,B p ∂μ) = (∫ p,A p ∂μ)+∑ i,∫ p,Y i p ∂μ := by
    rw [hEq,integral_add hA hSum,integral_finset_sum _ (fun i _ => hY i)]
  simp only [centeredKernelStatistic,Finset.sum_sub_distrib,hI]
  linarith only [h p]

end FixedMass

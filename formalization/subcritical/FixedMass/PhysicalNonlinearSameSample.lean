import FixedMass.PhysicalNonlinearIntervalIdentity

/-! The tested v9 ordinary flow between two cutoffs on one physical
sample. The earlier prefix has already been applied at the starting
cutoff, and the final cutoff can lie inside the last interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalOrdinaryStageJumpTest {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {n : ℕ}
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (p : Ω × (Fin n → UnitTorusCandidate)) : ℝ :=
  let ρ := (q i).radius
  let hρ := (q i).radius_pos
  let Q := physicalOrdinaryLastJumpKernel hm hρ (mul_pos hα (sq_pos_of_pos hρ))
    (physicalScreeningPrefixSection m hm U (physicalStagePrefix q i))
    (physicalScreeningOnProduct m hm U (physicalStagePrefix q i))
  physicalKernelSourceCellPairing (fun z ↦ (Q z).re)
    (physicalResidualTensorTest c f k s t (α*ρ^2)) univ (screeningPrefixView i.isLt p)

theorem measurable_physicalOrdinaryStageJumpTest {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {n : ℕ}
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n) (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) :
    Measurable (physicalOrdinaryStageJumpTest hm hα U q i c f k s t) := by
  let ρ := (q i).radius
  let hρ := (q i).radius_pos
  let hθ := mul_pos hα (sq_pos_of_pos hρ)
  let U₀ := physicalScreeningPrefixSection m hm U (physicalStagePrefix q i)
  let U₁ := physicalScreeningOnProduct m hm U (physicalStagePrefix q i)
  let Q := physicalOrdinaryLastJumpKernel hm hρ hθ U₀ U₁
  exact (measurable_physicalKernelSourceCellPairing (fun z ↦ (Q z).re)
    (Complex.continuous_re.measurable.comp (measurable_physicalOrdinaryLastJumpKernel hm hρ hθ U₀ U₁))
    (physicalResidualTensorTest c f k s t (α*ρ^2)) univ).comp (measurable_screeningPrefixView i.isLt)

set_option maxHeartbeats 1300000 in
theorem physicalOrdinaryStageJumpTest_eq_operator {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {n : ℕ}
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n) (v : ℝ) (hv : cutoffTime r₀ v = (q i).radius^2)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ v ≤ s i) (ht : ∀ i, α*cutoffTime r₀ v ≤ t i)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    let V (j : Fin (n+1)) := effectivePotential (cutoffGreenLog m hm r₀ v)
      (physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ j.isLt) p)
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (hs i))
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (ht i))
    physicalOrdinaryStageJumpTest hm hα U q i c f k s t p = F (V i.succ)-F (V i.castSucc) := by
  intro V F
  let hρ := (q i).radius_pos
  let U₀ := physicalScreeningPrefixSection m hm U (physicalStagePrefix q i)
  let U₁ := physicalScreeningOnProduct m hm U (physicalStagePrefix q i)
  let p' := screeningPrefixView i.isLt p
  have hs' (j : I) : α*(q i).radius^2 ≤ s j := by simpa only [hv] using hs j
  have ht' (j : I) : α*(q i).radius^2 ≤ t j := by simpa only [hv] using ht j
  have h := physicalOrdinaryLastJumpSourceCell_residualTensor_eq_tested_operator
    hm hρ hα U₀ U₁ p' c f k s t hs' ht'
  change physicalOrdinaryStageJumpTest hm hα U q i c f k s t p =
    F (effectivePotential (cutoffGreen m ((q i).radius^2) hm (pow_pos hρ 2)) (U₁.operator p') -
       effectivePotential (cutoffGreen m ((q i).radius^2) hm (pow_pos hρ 2)) (U₀.operator p')) at h
  rw [h,F.map_sub]
  dsimp only [V]
  rw [physicalScreeningPrefixOperator_post m hm U q i p,physicalScreeningPrefixOperator_pre m hm U q i p]
  rw [cutoffGreenLog,hv,cutoffGreenPath_of_pos hm (sq_pos_of_pos hρ)]

def physicalScreeningSuffixSection {Ω : Type*} [MeasurableSpace Ω] {ℓ n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
    (i : Fin (n+1)) : ScreeningPotentialSection (Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
  physicalScreeningOnSchedulePrefix m hm U q (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ)

set_option maxHeartbeats 2100000 in
theorem physicalOrdinaryMixedHeatTest_suffix_telescope
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {ℓ n : ℕ} {m r₀ α b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2)
    (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
    (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate))
    (a : Fin (n+1) → ℝ) (ha : Monotone a) (hab : a (Fin.last n) ≤ b)
    (hRadius : ∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q (Fin.natAdd ℓ i)).radius^2)
    (hUnit : ∀ (i : Fin n) v, v ∈ Icc (a i.castSucc) (a i.succ) →
      IsUnit (1-(physicalScreeningSuffixSection m hm U q i.castSucc).operator p*cutoffGreenLog m hm r₀ v))
    (hLast : ∀ v ∈ Icc (a (Fin.last n)) b,
      IsUnit (1-(physicalScreeningSuffixSection m hm U q (Fin.last n)).operator p*cutoffGreenLog m hm r₀ v))
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ b ≤ s i) (ht : ∀ i, α*cutoffTime r₀ b ≤ t i) :
    let U' := physicalScreeningSuffixSection m hm U q
    let V (i : Fin (n+1)) (v : ℝ) := ordinaryEffectivePath hm r₀ (U' i).operator v p
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs i))
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht i))
    let ψ (p : ℝ × (UnitTorus × UnitTorus)) := physicalResidualTensorTest c f k s t (α*cutoffTime r₀ p.1) p.2
    let X (i : Fin (n+1)) (u v : ℝ) := ∫ w in u..v, physicalFrozenNonlinearPairing hm hr₀ hα (U' i).operator ψ univ w p
    F (V (Fin.last n) b)-F (V 0 (a 0)) =
      X (Fin.last n) (a (Fin.last n)) b +
      ∑ i : Fin n, (X i.castSucc (a i.castSucc) (a i.succ) +
        physicalOrdinaryStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t p) := by
  intro U' V F ψ X
  have hFinal : X (Fin.last n) (a (Fin.last n)) b = F (V (Fin.last n) b)-F (V (Fin.last n) (a (Fin.last n))) :=
    physicalFrozenNonlinearPairing_residualTensor_interval_eq_sub hm hr₀ hα hα' hab (U' (Fin.last n)) p hLast c f k s t hs ht
  have hUp (i : Fin n) : α*cutoffTime r₀ (a i.succ) ≤ α*cutoffTime r₀ b :=
    mul_le_mul_of_nonneg_left (monotone_cutoffTime r₀ ((ha (Fin.le_last _)).trans hab)) hα.le
  have hInterval (i : Fin n) : X i.castSucc (a i.castSucc) (a i.succ) =
      F (V i.castSucc (a i.succ))-F (V i.castSucc (a i.castSucc)) := by
    refine physicalFrozenNonlinearPairing_residualTensor_interval_eq_sub hm hr₀ hα hα' (ha ?_)
      (U' i.castSucc) p (hUnit i) c f k s t (fun j ↦ (hUp i).trans (hs j)) (fun j ↦ (hUp i).trans (ht j))
    exact Nat.le_succ i.val
  have hJump (i : Fin n) : physicalOrdinaryStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t p =
      F (V i.succ (a i.succ))-F (V i.castSucc (a i.succ)) := by
    have h := physicalOrdinaryStageJumpTest_eq_operator hm hr₀ hα U q (Fin.natAdd ℓ i) (a i.succ) (hRadius i)
      c f k s t (fun j ↦ (hUp i).trans (hs j)) (fun j ↦ (hUp i).trans (ht j)) p
    simpa only [V,ordinaryEffectivePath,U',physicalScreeningSuffixSection,physicalScreeningOnSchedulePrefix_operator,Nat.add_succ] using h
  have hInc (i : Fin n) : X i.castSucc (a i.castSucc) (a i.succ) +
      physicalOrdinaryStageJumpTest hm hα U q (Fin.natAdd ℓ i) c f k s t p =
      F (V i.succ (a i.succ))-F (V i.castSucc (a i.castSucc)) := by
    rw [hInterval,hJump]
    abel
  simp_rw [hFinal,hInc,sum_fin_successive_sub (fun i ↦ F (V i (a i)))]
  abel

theorem ae_centeredKernelStatistic_finite_increment_sum
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    (A B : Ω → ℝ) (Y : I → Ω → ℝ) (hA : Integrable A μ) (hY : ∀ i, Integrable (Y i) μ)
    (h : ∀ᵐ p ∂μ, B p-A p = ∑ i, Y i p) :
    ∀ᵐ p ∂μ, centeredKernelStatistic μ B p-centeredKernelStatistic μ A p =
      ∑ i, centeredKernelStatistic μ (Y i) p := by
  have hEq : B =ᵐ[μ] fun p ↦ A p+∑ i, Y i p := by
    filter_upwards [h] with p hp
    linarith only [hp]
  have hSum : Integrable (fun p ↦ ∑ i, Y i p) μ := integrable_finset_sum _ (fun i _ ↦ hY i)
  have hI : (∫ p, B p ∂μ) = (∫ p, A p ∂μ) + ∑ i, ∫ p, Y i p ∂μ := by
    rw [integral_congr_ae hEq,integral_add hA hSum,integral_finset_sum _ (fun i _ ↦ hY i)]
  filter_upwards [h] with p hp
  simp only [centeredKernelStatistic,Finset.sum_sub_distrib,hI]
  linarith only [hp]

end FixedMass

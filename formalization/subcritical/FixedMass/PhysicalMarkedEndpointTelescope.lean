import FixedMass.PhysicalMarkedTestedState

/-! The marked clock starts inside a geometric interval in the
mesoscopic case. Centering commutes with the reverse finite sequence of
the ensuing actual stage increments. -/

open Function MeasureTheory PAM4D
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedEndpointTelescopeUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem centeredKernelStatistic_reverse_endpoint_sum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (cut count : ℕ) (hcount : count ≤ cut)
    (hX : ∀ i ∈ Finset.Icc (cut-count) cut, Integrable (X i) μ) (p : Ω) :
    centeredKernelStatistic μ (X cut) p = centeredKernelStatistic μ (X (cut-count)) p +
      ∑ i ∈ Finset.range count, centeredKernelStatistic μ (fun w => X (cut-i) w-X (cut-(i+1)) w) p := by
  induction count with
  | zero => simp
  | succ count ih =>
      have h := ih (by omega) (fun i hi => hX i (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩))
      have h₀ : Integrable (X (cut-(count+1))) μ := hX _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le _ _⟩)
      have h₁ : Integrable (X (cut-count)) μ :=
        hX _ (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩)
      have hD : centeredKernelStatistic μ (fun w => X (cut-count) w-X (cut-(count+1)) w) p =
          centeredKernelStatistic μ (X (cut-count)) p-centeredKernelStatistic μ (X (cut-(count+1))) p := by
        unfold centeredKernelStatistic
        rw [integral_sub h₁ h₀]
        ring
      rw [Finset.sum_range_succ,hD,h]
      abel

theorem physicalMarked_reverse_reached_endpoint_sum
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ r₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (L a start : ℝ) (U : ScreeningPotentialSection Ω)
    {N : ℕ} (q : Fin N → ScreeningRadius) (startIndex cut : ℕ)
    (hIndex : startIndex ≤ cut) (hCut : cut ≤ N)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ l, 0 ≤ s l) (ht : ∀ l, 0 ≤ t l) :
    let M := physicalScreeningProductLaw P L q
    let θ (i : ℕ) := max start ((i:ℝ)*Real.log a)
    let F := physicalMixedHeatTensorFunctional c f k s t hs ht
    let J (i : ℕ) (p : Ω × (Fin N → UnitTorusCandidate)) :=
      F (effectiveMarked (cutoffGreenLog m hm r₀ (θ i))
        ((physicalScreeningOnSchedulePrefix m hm U q (Nat.min_le_right i N)).operator p))
    (∀ i ∈ Finset.Icc startIndex cut, ∀ᵐ p ∂M,
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (θ i))) δ
        ((physicalScreeningOnSchedulePrefix m hm U q (Nat.min_le_right i N)).operator p)) →
    ∀ p, centeredKernelStatistic M (J cut) p = centeredKernelStatistic M (J startIndex) p +
      ∑ i ∈ Finset.range (cut-startIndex),
        centeredKernelStatistic M (fun p => J (cut-i) p-J (cut-(i+1)) p) p := by
  intro M θ F J hGap p
  have hNat : cut-(cut-startIndex) = startIndex := by omega
  have h := centeredKernelStatistic_reverse_endpoint_sum J cut (cut-startIndex) (Nat.sub_le _ _) (μ := M)
    (by
      simpa only [hNat] using fun i hi => integrable_physicalMarkedTestedState_of_gap M hm hδ hr₀ (θ i)
        (physicalScreeningOnSchedulePrefix m hm U q (Nat.min_le_right i N)) c f k s t hs ht (hGap i hi)) p
  simpa only [hNat] using h

end FixedMass

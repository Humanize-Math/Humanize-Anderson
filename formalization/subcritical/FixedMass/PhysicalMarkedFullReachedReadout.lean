import FixedMass.PhysicalOrdinaryReachedWindow
import FixedMass.PhysicalOrdinaryRarePrefixReadout
import FixedMass.PhysicalLateStagePrefixBounds
import FixedMass.RareRayleighScales

/-! A reached prefix has the same valid and almost-sure gaps and
previous candidate costs when read on the full physical schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedFullReachedReadoutUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem physicalMarked_full_reached_readout
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m α δ a B H rate rareRate A z₁ : ℝ} (hm : 0 < m) (hα : 0 < α)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
    (step : ℕ → ∀ n, Fin (head n))
    (L r₀ T floor reach : ℕ → ℝ) (hr₀ : ∀ n, 0 < r₀ n)
    (U : ℕ → ScreeningPotentialSection Ω) (d : RareRayleighScales)
    (stop : ℕ → ℕ → ℝ) :
    let c (i : ℕ) := (i:ℝ)*Real.log a
    let qHead n := q n ∘ Fin.castLE (hHead n)
    let cut (j n : ℕ) := head n-j
    let hcut (j n : ℕ) : cut j n ≤ N n := (Nat.sub_le _ _).trans (hHead n)
    let view (j n : ℕ) := q n ∘ Fin.castLE (hcut j n)
    let stage (j n : ℕ) := Fin.castLE (hHead n) (step j n)
    let turn (j n : ℕ) := physicalStagePrefix (q n) (stage j n) ∘ Fin.castSucc
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (reach n)
        rate rareRate A (floor n) z₁ (T n) (U n) (qHead n)) →
    (∀ j n, ρ j n = r₀ n*Real.exp (stop j n)) →
    (∀ j n, stop j n ∈ Icc (c (cut j n)) (if cut j n = head n then T n else c (cut j n+1))) →
    (∀ j n p, physicalScreeningGapAt m hm (hρ j n) δ
      ((physicalScreeningValidOnProduct hm (U n) (view j n)).operator p)) ∧
    (∀ j n, ∀ᵐ p ∂physicalScreeningProductLaw P (L n) (q n), physicalScreeningGapAt m hm (hρ j n) δ
      ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hcut j n)).operator p)) ∧
    (∀ j n, physicalScreeningProductLaw P (L n) (turn j n)
      {p | screeningEnergy m hm (q n (stage j n))
        (physicalScreeningOnProduct m hm (U n) (turn j n)) p 0 < 5*(q n (stage j n)).delta}
          ≤ ENNReal.ofReal (Real.exp (-(rareRate*L n)))) := by
  intro c qHead cut hcut view stage turn ρ hρ hWin hRadius hStop
  have hPrefix (j n : ℕ) : qHead n ∘ Fin.castLE (Nat.sub_le (head n) j) = view j n :=
    funext fun _ => congrArg (q n) (Fin.ext rfl)
  have hV (j n : ℕ) (p) : physicalScreeningGapAt m hm (hρ j n) δ
      ((physicalScreeningValidOnProduct hm (U n) (view j n)).operator p) := by
    have h := (hWin n).gap (cut j n) (Nat.sub_le _ _) (stop j n) (hStop j n) p
    rw [hPrefix j n] at h
    exact (physicalScreeningGapAt_congr_radius hm (hRadius j n) _).mpr h
  refine ⟨hV,?_,?_⟩
  · intro j n
    exact (measurePreserving_screeningPrefixView P (L n) (hcut j n) (q n)).quasiMeasurePreserving.ae
      (ae_physicalScreeningOnProduct_gap_of_valid hm (hρ j n) (L n) (U n) (view j n) (hV j n))
  · intro j n
    have hEq : qHead n ∘ Fin.castLE (step j n).isLt.le = turn j n :=
      funext fun _ => congrArg (q n) (Fin.ext rfl)
    have h := (hWin n).activation (step j n)
    dsimp only at h
    rw [hEq] at h
    exact h

end FixedMass

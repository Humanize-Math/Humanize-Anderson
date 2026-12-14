import FixedMass.PhysicalOrdinarySelectedClosureFromProbes
import FixedMass.PhysicalNonlinearEarlyPointPullback
import FixedMass.PhysicalRoughWindowPoly

/-! Ordinary tests at or below the retained head are actual tests on
the full marked candidate product, pulled back by its prefix map. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

private theorem measurePreserving_preimage_le_rare {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (h : MeasurePreserving g μ ν) (A : Set Ω') : μ (g ⁻¹' A) ≤ ν A := by
  calc
    _ ≤ μ (g ⁻¹' toMeasurable ν A) := measure_mono (preimage_mono (subset_toMeasurable ν A))
    _ = _ := (h.measure_preimage (measurableSet_toMeasurable ν A).nullMeasurableSet).trans
      (measure_toMeasurable A)

private theorem measurePreserving_exp_mgf_of_integrable_rare {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (h : MeasurePreserving g μ ν) (F : Ω' → ℝ) (s : ℝ)
    (hI : Integrable (fun w ↦ Real.exp (s*F w)) ν) :
    Integrable (fun w ↦ Real.exp (s*F (g w))) μ ∧ mgf (F ∘ g) μ s = mgf F ν s := by
  let G (w : Ω') := Real.exp (s*F w)
  have hMap : Integrable G (Measure.map g μ) := by
    rw [h.map_eq]
    exact hI
  refine ⟨(integrable_map_measure hMap.aestronglyMeasurable h.measurable.aemeasurable).1 hMap,?_⟩
  have hh := integral_map (μ := μ) h.measurable.aemeasurable hMap.aestronglyMeasurable
  rw [h.map_eq] at hh
  exact hh.symm

theorem RareRayleighScales.physicalOrdinaryWeightedKernelReadout_prefix_view (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m α : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) (D : RareWeightedProbeFamily)
    (U₀ : ScreeningPotentialSection Ω) {N H : ℕ} (q : Fin N → ScreeningRadius) (hHead : H ≤ N)
    (cut : ℕ → ℕ) (hCut : ∀ j, cut j ≤ H) (i : RareWeightedTestIndex) (n : ℕ)
    (w : Ω × (Fin N → UnitTorusCandidate)) :
    d.physicalOrdinaryWeightedKernelReadout hm hα D
      (fun j ↦ (physicalScreeningOnSchedulePrefix m hm U₀ q ((hCut j).trans hHead)).operator w) i n =
    d.physicalOrdinaryWeightedKernelReadout hm hα D
      (fun j ↦ (physicalScreeningOnSchedulePrefix m hm U₀ (q ∘ Fin.castLE hHead) (hCut j)).operator
        (screeningPrefixView hHead w)) i n := by
  congr 1

def RareRayleighScales.ordinaryWeightedProbeBad (d : RareRayleighScales)
    {Ω : Type*} (D : RareWeightedProbeFamily) (Cerr barη : ℝ) (pErr : ℕ)
    (i : RareWeightedTestIndex) (n : ℕ) (E : ℝ) (Y X : Ω → ℝ) : Set Ω :=
  if d.η i.1 < barη then
    {w | Cerr*(Real.sqrt (d.τ i.1 n)/(d.L n)⁻¹)^2*
      (1+|Real.log (Real.sqrt (d.τ i.1 n)/(d.L n)⁻¹)|)^pErr*
      (rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2))
      +E < ‖Y w-X w‖}
  else ∅

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 3500 in
theorem physicalRare_weighted_profiles_lift_from_actual_prefix
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m α cost v Cerr barη : ℝ} (hm : 0 < m) (hα : 0 < α) (pErr : ℕ)
    (d : RareRayleighScales) (D : RareWeightedProbeFamily)
    {N H : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius) (hHead : ∀ n, H n ≤ N n)
    (cut : ℕ → ℕ → ℕ) (hCut : ∀ j n, cut j n ≤ H n)
    (ell : ℕ → ℝ) (U₀ : ℕ → ScreeningPotentialSection Ω) (Eerr : RareWeightedTestIndex → ℕ → ℝ)
    (X : ∀ n, (Ω × (Fin (H n) → UnitTorusCandidate)) → ℕ → ℝ) :
    let q₀ (n : ℕ) := q n ∘ Fin.castLE (hHead n)
    let view (n : ℕ) := screeningPrefixView (Ω := Ω) (hHead n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (ell n) (q n)
    let ν (n : ℕ) := physicalScreeningProductLaw P (ell n) (q₀ n)
    let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) ((hCut j n).trans (hHead n))
    let U' (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q₀ n) (hCut j n)
    let Xfull (n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) (i : ℕ) := X n (view n w) i
    let t (j : ℕ) := α*(d.η j)^2
    let ht (j : ℕ) := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
    let f (i : ℕ) := rareLinearDiagonal (ht (rareWeightedProbeIndex i).1) (t (rareWeightedProbeIndex i).1)
      (D.leftLp i) (D.rightLp i)
    let Y (i : RareWeightedTestIndex) (n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) :=
      d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j ↦ (U j n).operator w) i n
    let Y' (i : RareWeightedTestIndex) (n : ℕ) (w : Ω × (Fin (H n) → UnitTorusCandidate)) :=
      d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j ↦ (U' j n).operator w) i n
    let BadOrd (i : RareWeightedTestIndex) (n : ℕ) :=
      d.ordinaryWeightedProbeBad D Cerr barη pErr i n (Eerr i n) (Y i n) (fun w ↦ Xfull n w (Encodable.encode i))
    let BadPre (i : RareWeightedTestIndex) (n : ℕ) :=
      d.ordinaryWeightedProbeBad D Cerr barη pErr i n (Eerr i n) (Y' i n) (fun w ↦ X n w (Encodable.encode i))
    (∀ k, ∃ b > cost, ∀ᶠ n in atTop, ν n (rareWeightedExclusions BadPre k n) ≤ ENNReal.ofReal (Real.exp (-b*ell n))) →
    (∀ (s : Finset ℕ) (z : s → ℚ) n t,
      Integrable (fun w ↦ Real.exp ((t*ell n)*∑ k : s, (z k : ℝ)*X n w k)) (ν n)) →
    (∀ (s : Finset ℕ) (z : s → ℚ) (t e : ℝ), 0 < e → ∀ᶠ n in atTop,
      mgf (fun w ↦ ∑ k : s, (z k : ℝ)*X n w k) (ν n) (t*ell n) ≤
        Real.exp ((t^2*(v*‖∑ k : s, (z k : ℝ) • f k‖^2)/2+e)*ell n)) →
    (∀ i, ∃ b > cost, ∀ᶠ n in atTop, μ n (BadOrd i n) ≤ ENNReal.ofReal (Real.exp (-b*ell n))) ∧
    (∀ (s : Finset ℕ) (z : s → ℚ) n t,
      Integrable (fun w ↦ Real.exp ((t*ell n)*∑ k : s, (z k : ℝ)*Xfull n w k)) (μ n)) ∧
    (∀ (s : Finset ℕ) (z : s → ℚ) (t e : ℝ), 0 < e → ∀ᶠ n in atTop,
      mgf (fun w ↦ ∑ k : s, (z k : ℝ)*Xfull n w k) (μ n) (t*ell n) ≤
        Real.exp ((t^2*(v*‖∑ k : s, (z k : ℝ) • f k‖^2)/2+e)*ell n)) := by
  intro q₀ view μ ν U U' Xfull t ht f Y Y' BadOrd BadPre hBad hInt hMGF
  have hView (n : ℕ) : MeasurePreserving (view n) (μ n) (ν n) :=
    measurePreserving_screeningPrefixView P (ell n) (hHead n) (q n)
  have hY (i : RareWeightedTestIndex) (n : ℕ) (p : Ω × (Fin (N n) → UnitTorusCandidate)) :
      Y i n p = Y' i n (view n p) :=
    d.physicalOrdinaryWeightedKernelReadout_prefix_view hm hα.le D (U₀ n) (q n) (hHead n)
      (fun j ↦ cut j n) (fun j ↦ hCut j n) i n p
  have hBadEq (i : RareWeightedTestIndex) (n : ℕ) : BadOrd i n = view n ⁻¹' BadPre i n := by
    ext p
    by_cases h : d.η i.1 < barη
    · simp only [BadOrd,BadPre,RareRayleighScales.ordinaryWeightedProbeBad,if_pos h,Set.mem_preimage,
        Set.mem_setOf_eq,hY,Xfull]
    · simp only [BadOrd,BadPre,RareRayleighScales.ordinaryWeightedProbeBad,if_neg h,Set.preimage_empty]
  have hAll (s : Finset ℕ) (z : s → ℚ) (n : ℕ) (t : ℝ) :=
    measurePreserving_exp_mgf_of_integrable_rare (hView n) (fun p ↦ ∑ k : s,(z k:ℝ)*X n p k) (t*ell n)
      (hInt s z n t)
  refine ⟨?_,fun s z n t ↦ (hAll s z n t).1,?_⟩
  · intro i
    obtain ⟨b,hb,hbEv⟩ := hBad (Encodable.encode i)
    refine ⟨b,hb,?_⟩
    filter_upwards [hbEv] with n hn
    rw [rareWeightedExclusions,Encodable.encodek] at hn
    rw [hBadEq]
    exact (measurePreserving_preimage_le_rare (hView n) (BadPre i n)).trans hn
  · intro s z t e he
    filter_upwards [hMGF s z t e he] with n hn
    exact (hAll s z n t).2.le.trans hn

end FixedMass


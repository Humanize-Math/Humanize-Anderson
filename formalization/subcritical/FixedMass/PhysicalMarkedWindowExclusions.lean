import FixedMass.PhysicalGeometricMarkedCellCover
import FixedMass.PhysicalMarkedCandidateHoles

/-! Countable marked window exclusions on one genuine geometric
screening experiment. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_geometricRareMarked_window_exclusions
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B c a δ d J D strength : ℝ} (hm : 0 < m)
    (hB : 16 ≤ B) (hc : 0 < c) (ha : 1 < a) (hδ : 0 < δ) (hd : 0 < d) (hJ : 0 < J) (hD : 0 ≤ D)
    (L ε R r counterterm : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hε : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (i : ℕ → ∀ n, Fin (screeningCount (c*ε n) a (R n))) (o : UnitTorus)
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    (hGeo : ∀ᶠ n in atTop, c*ε n ≤ R n ∧ R n ≤ 2 ∧ B*R n ≤ 8) :
    let q (n : ℕ) := geometricScreeningSteps (mul_pos hc (hε n)) ha (rFinal := R n) B δ
    let Q (j n : ℕ) := q n (i j n)
    let u (j n : ℕ) := physicalStagePrefix (q n) (i j n)
    let U (n : ℕ) := clampedScreeningInitial hD strength (ε n) (counterterm n) (φ.sample W (ε n))
      (φ.measurable_sample W (ε n))
    let μ₀ (j n : ℕ) := physicalScreeningProductLaw P (L n) (u j n ∘ Fin.castSucc)
    let U₀ (j n : ℕ) := physicalScreeningOnProduct m hm (U n) (u j n ∘ Fin.castSucc)
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    let Jstep (j n : ℕ) (p : Ω × (Fin (screeningCount (c*ε n) a (R n)) → UnitTorusCandidate)) :=
      physicalScreeningLastJump m hm (U n) (u j n) (screeningPrefixView (i j n).isLt p)
    (∀ j, Tendsto (fun n => (Q j n).radius/r n) atTop (𝓝 (η j))) →
    (∀ j, ∀ᶠ n in atTop,
      μ₀ j n {p | screeningEnergy m hm (Q j n) (U₀ j n) p 0 < 5*(Q j n).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L n)))) →
    ∃ (K : ℕ) (BadCell BadHole : ℕ → ∀ n, Set (Ω × (Fin (screeningCount (c*ε n) a (R n)) → UnitTorusCandidate))),
      (∀ k n, MeasurableSet (BadCell k n) ∧ MeasurableSet (BadHole k n)) ∧
      (∀ k, ∀ᶠ n in atTop, μ n (BadCell k n) ≤ ENNReal.ofReal (Real.exp (-(J*L n))) ∧
        μ n (BadHole k n) ≤ ENNReal.ofReal (Real.exp (-(J*L n)))) ∧
      (∀ j M : ℕ, ∀ᶠ n in atTop, ∀ p ∉ BadCell (Nat.pair j M) n,
        ∃ S : Finset UnitTorus, S.card ≤ K ∧
          ∀ y ∈ closedBall o ((M:ℝ)*r n), Jstep j n p y ≠ 0 → ∃ x ∈ S, y ∈ closedBall x ((Q j n).radius/2)) ∧
      ∀ j M : ℕ, ∀ n, ∀ p ∉ BadHole (Nat.pair j M) n,
        p.2 (i j n) ∉ hasLocalUncoveredCandidatePoint (Q j n) o (r n*(M:ℝ)) := by
  intro q Q u U μ₀ U₀ μ Jstep hRel hRare
  classical
  have hB₀ : 0 < B := (show (0:ℝ) < 16 by norm_num).trans_le hB
  have hWidth (j n : ℕ) : (Q j n).width = B*(Q j n).radius := rfl
  have hGeoBounds (j : ℕ) : ∀ᶠ n in atTop, (Q j n).width ≤ 8 ∧ (Q j n).radius/2 ≤ 1 := by
    filter_upwards [hGeo] with n hn
    have hRad : (Q j n).radius ≤ R n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (i j n).isLt) (mul_pos hc (hε n)).le).trans
        (screeningCount_brackets (mul_pos hc (hε n)) ha hn.1).1
    have hWide := (mul_le_mul_of_nonneg_left hRad hB₀.le).trans hn.2.2
    exact ⟨(hWidth j n).trans_le hWide,by linarith only [hRad,hn.2.1]⟩
  obtain ⟨K,hK⟩ := exists_eventually_geometricRareMarked_cellCover φ hm hB hc ha hδ hd hJ
  let Good (k n : ℕ) (E : Set (Ω × (Fin (screeningCount (c*ε n) a (R n)) → UnitTorusCandidate))) :=
    MeasurableSet E ∧
    (∀ p ∉ E, ∃ S : Finset UnitTorus, S.card ≤ K ∧
      ∀ y ∈ closedBall o (((Nat.unpair k).2:ℝ)*r n), Jstep (Nat.unpair k).1 n p y ≠ 0 →
        ∃ x ∈ S, y ∈ closedBall x ((Q (Nat.unpair k).1 n).radius/2)) ∧
    μ n E ≤ ENNReal.ofReal (Real.exp (-(J*L n)))
  have hExists (k : ℕ) : ∀ᶠ n in atTop, ∃ E, Good k n E := by
    let j := (Nat.unpair k).1
    let M : ℝ := (Nat.unpair k).2
    have hR : ∀ᶠ n in atTop, (η j/2)*r n ≤ (Q j n).radius := by
      refine ((hRel j).eventually (Ioi_mem_nhds (half_lt_self (hη j)))).mono fun n hn => ?_
      exact (le_div_iff₀ (hr n)).1 hn.le
    filter_upwards [hL.eventually (hK (half_pos (hη j)) (show 0 ≤ M from Nat.cast_nonneg _)),
      hGeoBounds j,hR,hRare j] with n hn hGeoN hRelN hRareN
    exact hn W hD (hε n) (hr n) strength (counterterm n) o (i j n) hGeoN.1 hGeoN.2 hRelN hRareN
  let BadCell (k n : ℕ) : Set (Ω × (Fin (screeningCount (c*ε n) a (R n)) → UnitTorusCandidate)) :=
    if h : ∃ E, Good k n E then h.choose else ∅
  let BadHole (k n : ℕ) : Set (Ω × (Fin (screeningCount (c*ε n) a (R n)) → UnitTorusCandidate)) :=
    {p | p.2 (i (Nat.unpair k).1 n) ∈ hasLocalUncoveredCandidatePoint (Q (Nat.unpair k).1 n) o
      (r n*((Nat.unpair k).2:ℝ))}
  have hCell (k : ℕ) : ∀ᶠ n in atTop, Good k n (BadCell k n) := (hExists k).mono fun n hn => by
    simpa only [BadCell,dif_pos hn] using hn.choose_spec
  have hHole (k : ℕ) : ∀ᶠ n in atTop, μ n (BadHole k n) ≤ ENNReal.ofReal (Real.exp (-(J*L n))) := by
    let j := (Nat.unpair k).1
    let ηrel (n : ℕ) := (Q j n).radius/r n
    have hRadius (n : ℕ) : (q n (i j n)).radius = r n*ηrel n := by
      change (Q j n).radius = r n*((Q j n).radius/r n)
      field_simp [(hr n).ne']
    exact eventually_physicalMarkedCandidate_hole_exclusion P (fun n => screeningCount (c*ε n) a (R n))
      L r ηrel hL hr hB₀ (hη j) (hRel j) q (i j) hRadius (hWidth j)
      ((hGeoBounds j).mono (fun _ hn => hn.1)) o ((Nat.unpair k).2:ℝ) J
  refine ⟨K,BadCell,BadHole,?_,?_,?_,?_⟩
  · intro k n
    have hCellMeas : MeasurableSet (BadCell k n) := by
      by_cases h : ∃ E, Good k n E
      · simpa only [BadCell,dif_pos h] using h.choose_spec.1
      · simpa only [BadCell,dif_neg h] using (MeasurableSet.empty : MeasurableSet (∅ : Set _))
    have hMap := measurePreserving_physicalStageCandidate P (L n) (q n) (i (Nat.unpair k).1 n)
    exact ⟨hCellMeas,(measurableSet_hasLocalUncoveredCandidatePoint _ _ _).preimage hMap.measurable⟩
  · exact fun k => ((hCell k).mono (fun _ hn => hn.2.2)).and (hHole k)
  · intro j M
    refine (hCell (Nat.pair j M)).mono fun n hn => ?_
    simpa only [Good,Nat.unpair_pair] using hn.2.1
  · intro j M n p hn
    simpa only [BadHole,Nat.unpair_pair,mem_setOf_eq] using hn

end FixedMass

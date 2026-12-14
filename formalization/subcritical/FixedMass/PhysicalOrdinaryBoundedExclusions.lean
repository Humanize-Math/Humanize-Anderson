import FixedMass.PhysicalOrdinaryRareWindowSelection
import FixedMass.PhysicalOrdinaryRarePrefixReadout

/-! Every actual earlier stage in a bounded zoom has a uniformly
positive size relative to the observation. Its fixed-window absence
can be imposed in the original full product at the rare rate. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3300000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_boundedZoom_window_exclusions
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε r L Bclamp C : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n) (hBclamp : ∀ n, 0 ≤ Bclamp n)
    (hL : Tendsto L atTop atTop)
    {m B strength dRare Pcost η : ℝ} (hm : 0 < m) (hB : 16 ≤ B) (hη : 0 < η) (hRare : Pcost < dRare)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ N n) :
    let U₀ (n : ℕ) := clampedScreeningInitial (hBclamp n) strength (ε n) (C n)
      (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    (∀ᶠ n in atTop, ∀ i : Fin (N n), i.val < k n →
      let Q := q n i
      let u := q n ∘ Fin.castLE i.isLt
      let v := u ∘ Fin.castSucc
      (Q.width = B*Q.radius ∧ Q.width ≤ 8 ∧ 0 < Q.delta ∧ Q.radius/2 ≤ 1) ∧ η*r n ≤ Q.radius ∧
      physicalScreeningProductLaw P (L n) v
        {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm (U₀ n) v) p 0 < 5*Q.delta} ≤
          ENNReal.ofReal (Real.exp (-(dRare*L n)))) →
    ∃ Bad : ℕ → ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate)),
      (∀ j n, MeasurableSet (Bad j n)) ∧
      (∀ j, ∃ d > Pcost, ∀ᶠ n in atTop, μ n (Bad j n) ≤ ENNReal.ofReal (Real.exp (-d*L n))) ∧
      ∀ j M : ℕ, ∀ᶠ n in atTop, ∀ p ∉ Bad (Nat.pair j M) n,
        ∀ i : Fin (N n), i.val=j → i.val<k n → ∀ x ∈ closedBall (0:UnitTorus) ((M:ℝ)*r n),
          physicalScreeningLastJump m hm (U₀ n) (q n ∘ Fin.castLE i.isLt) (screeningPrefixView i.isLt p) x = 0 := by
  intro U₀ μ hGeom
  classical
  let d := (Pcost+dRare)/2
  have hd : Pcost < d := by dsimp only [d]; linarith only [hRare]
  have hD : d < dRare := by dsimp only [d]; linarith only [hRare]
  let J (j n : ℕ) (p : Ω × (Fin (N n) → UnitTorusCandidate)) (x : UnitTorus) : ℝ :=
    if h : j<k n then
      let i : Fin (N n) := ⟨j,h.trans_le (hk n)⟩
      physicalScreeningLastJump m hm (U₀ n) (q n ∘ Fin.castLE i.isLt) (screeningPrefixView i.isLt p) x
    else 0
  have hLoc (j M : ℕ) : ∃ d' > Pcost, ∀ᶠ n in atTop,
      ∃ E : Set (Ω × (Fin (N n) → UnitTorusCandidate)),
        MeasurableSet E ∧ μ n E ≤ ENNReal.ofReal (Real.exp (-d'*L n)) ∧
        ∀ p ∉ E, ∀ x ∈ closedBall (0:UnitTorus) ((M:ℝ)*r n), J j n p x = 0 := by
    refine ⟨d,hd,?_⟩
    filter_upwards [hGeom,hL.eventually (eventually_exists_physicalOrdinaryRareWindow_exclusion hm hB hη
      (Nat.cast_nonneg M) hD)] with n hn hnProb
    by_cases h : j < k n
    · let i : Fin (N n) := ⟨j,h.trans_le (hk n)⟩
      have hQ : ((q n ∘ Fin.castLE i.isLt) (Fin.last i.val)) = q n i := congrArg (q n) (Fin.ext rfl)
      have h' := hnProb φ W i.isLt (q n) (hBclamp n) (hε n) (hr n) strength (C n) 0
      obtain ⟨hG,hs,hR⟩ := hn i h
      have hW : ((q n ∘ Fin.castLE i.isLt) (Fin.last i.val)).width =
          B*((q n ∘ Fin.castLE i.isLt) (Fin.last i.val)).radius := hQ ▸ hG.1
      have hWS : ((q n ∘ Fin.castLE i.isLt) (Fin.last i.val)).width ≤ 8 := hQ ▸ hG.2.1
      have hδ : 0 < ((q n ∘ Fin.castLE i.isLt) (Fin.last i.val)).delta := hQ ▸ hG.2.2.1
      have hHalf : ((q n ∘ Fin.castLE i.isLt) (Fin.last i.val)).radius/2 ≤ 1 := hQ ▸ hG.2.2.2
      have hScale : η*r n ≤ ((q n ∘ Fin.castLE i.isLt) (Fin.last i.val)).radius := hQ ▸ hs
      obtain ⟨E,hE,hZero,hMeasure⟩ := h' hW hWS hδ hHalf hScale (hQ ▸ hR)
      exact ⟨E,hE,by simpa only [neg_mul] using hMeasure,fun p hp x hx ↦ by
        simpa only [J,dif_pos h] using hZero p hp x hx⟩
    · exact ⟨∅,MeasurableSet.empty,by simp,fun _ _ _ _ ↦ by simp only [J,dif_neg h]⟩
  obtain ⟨Bad,hBmeas,hBprob,hZ⟩ := exists_physicalOrdinary_countable_window_exclusions
    μ L r (fun _ ↦ 0) J hLoc
  refine ⟨Bad,hBmeas,hBprob,?_⟩
  intro j M
  filter_upwards [hZ j M] with n hn p hp i hi hik x hx
  subst j
  simpa only [J,dif_pos hik] using hn p hp x hx

end FixedMass

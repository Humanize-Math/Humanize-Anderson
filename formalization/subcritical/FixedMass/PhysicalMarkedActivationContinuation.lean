import FixedMass.PhysicalMarkedBoundedContinuation
import FixedMass.PhysicalContinuationFailureSequence
import FixedMass.PhysicalContinuationData

/-! Uniform activation improvement on the reached physical history.
Any remaining contradiction takes place along the actual high-zoom
failure sequence, with the probability cost fixed by the manuscript. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedActivationContinuationUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

structure PhysicalMarkedActivationGeometry
    (ε r L C c β δ strength A : ℝ) {N : ℕ} (q : Fin (N+1) → ScreeningRadius) : Prop where
  log_eq : L = logCutoff ε
  cutoff_pos : 0 < ε
  cutoff_lt_one : ε < 1
  microscopic_le_radius : c*ε ≤ r
  radius_le_one : r ≤ 1
  counterterm_bound : (c*ε)^2*|C| ≤ A*(coupling strength ε)^2
  stage_radius : (q (Fin.last N)).radius = r
  stage_width : (q (Fin.last N)).width = 2*β*r
  stage_delta : (q (Fin.last N)).delta = δ

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalMarked_activation_half_of_highZoom_uniform
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength ν m δ : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) (hm : 0 < m) (hδ : 0 < δ)
    (hBudget : 6*δ < 1-Real.sqrt (1-ν)) :
    ∃ B₀ > 0, ∀ {Bclip c β A : ℝ} (hBclip : B₀ ≤ Bclip) (hBc : 0 ≤ Bclip)
      (hc : 0 < c) (hβ : 0 < β)
      {I : ℝ → Type} (ε r C : ∀ L, I L → ℝ) (N : ∀ L, I L → ℕ)
      (q : ∀ L (i : I L), Fin (N L i+1) → ScreeningRadius),
      let geom (L : ℝ) (i : I L) :=
        PhysicalMarkedActivationGeometry (ε L i) (r L i) L (C L i) c β δ strength A (q L i)
      let U (L : ℝ) (i : I L) := clampedScreeningInitial hBc strength (ε L i) (C L i)
        (φ.sample W (ε L i)) (φ.measurable_sample W (ε L i))
      let prob (L : ℝ) (i : I L) := physicalContinuationActivationProbability P L m hm (U L i) (q L i)
      let t (L : ℝ) (i : I L) := scaleFraction (ε L i) c (r L i)
      let halfBound (L : ℝ) (i : I L) := (1/2)*Real.exp (-(ldBudget strength ν (t L i)*L))
      (∀ᶠ L in atTop, ∀ i : I L, geom L i) →
      (∀ (L : ℕ → ℝ) (i : ∀ n : ℕ, I (L n)) (t₀ : ℝ), Tendsto L atTop atTop →
        (∀ n, geom (L n) (i n)) → Tendsto (fun n => ε (L n) (i n)/r (L n) (i n)) atTop (𝓝 0) →
        t₀ ∈ Icc 0 1 → Tendsto (fun n => t (L n) (i n)) atTop (𝓝 t₀) →
        (∀ n, halfBound (L n) (i n) < prob (L n) (i n)) → False) →
      ∀ᶠ L in atTop, ∀ i : I L, prob L i ≤ halfBound L i := by
  obtain ⟨B₀,hB₀,hBounded⟩ := exists_physicalMarked_boundedZoom_no_failure hTalenti φ W
    hstrength hcrit hν hν₁ hm hδ hBudget
  refine ⟨B₀,hB₀,?_⟩
  intro Bclip c β A hBclip hBc hc hβ I ε r C N q geom U prob t halfBound hGeom hHigh
  by_contra hNot
  let J (L : ℝ) := {i : I L // geom L i}
  let good (L : ℝ) (i : J L) := prob L i.1 ≤ halfBound L i.1
  have hFail : ¬ ∀ᶠ L in atTop, ∀ i : J L, good L i := by
    intro hg
    apply hNot
    filter_upwards [hg,hGeom] with L hL hL'
    exact fun i => hL ⟨i,hL' i⟩
  have hScale : ∀ᶠ L : ℝ in atTop, ∀ i : J L,
      0 < ε L i.1 ∧ ε L i.1 < 1 ∧ c*ε L i.1 ≤ r L i.1 ∧ (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0 :=
    .of_forall fun _ i => ⟨i.2.cutoff_pos,i.2.cutoff_lt_one,i.2.microscopic_le_radius,le_rfl,le_rfl⟩
  obtain ⟨L,p,s,_,t₀,hL,hBad,_,hs,_,ht₀,hRatio,_,hT⟩ :=
    exists_physicalContinuation_failure_sequence (fun L (i : J L) => ε L i.1)
      (fun L (i : J L) => r L i.1) (fun _ _ => 0) hc good hScale hFail
  let i (n : ℕ) := (p n).1
  have hG (n : ℕ) : geom (L n) (i n) := (p n).2
  have hBad' (n : ℕ) : halfBound (L n) (i n) < prob (L n) (i n) := lt_of_not_ge (hBad n)
  rcases eq_or_lt_of_le hs.1 with hZero | hs₀
  · exact hHigh L i t₀ hL hG (hZero.symm ▸ hRatio) ht₀ hT hBad'
  · let ε' (n : ℕ) := ε (L n) (i n)
    let r' (n : ℕ) := r (L n) (i n)
    let C' (n : ℕ) := C (L n) (i n)
    have hLog : Tendsto (fun n => logCutoff (ε' n)) atTop atTop :=
      hL.congr fun n => (hG n).log_eq
    have hr (n : ℕ) : 0 < r' n := (mul_pos hc (hG n).cutoff_pos).trans_le
      (hG n).microscopic_le_radius
    refine hBounded hBclip hBc ε' r' C' (fun n => (hG n).cutoff_pos) (fun n => (hG n).cutoff_lt_one)
      hr (fun n => (hG n).radius_le_one) hLog hc hs₀ hβ hRatio
      (.of_forall fun n => (hG n).counterterm_bound) (fun n => N (L n) (i n)) (fun n => q (L n) (i n))
      (fun n => (hG n).stage_radius) (fun n => (hG n).stage_width) (fun n => (hG n).stage_delta) ?_
    exact .of_forall fun n => by
      have h := (hBad' n).le
      let a (ell : ℝ) : Prop := (1/2)*Real.exp (-(ldBudget strength ν (t (L n) (i n))*ell)) ≤
        physicalContinuationActivationProbability P ell m hm (U (L n) (i n)) (q (L n) (i n))
      change a (L n) at h
      change a (logCutoff (ε' n))
      exact (hG n).log_eq ▸ h

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalMarked_activation_half_of_highZoom
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength ν m δ c β A : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) (hm : 0 < m) (hδ : 0 < δ) (hc : 0 < c) (hβ : 0 < β)
    (hBudget : 6*δ < 1-Real.sqrt (1-ν)) :
    ∃ B₀ > 0, ∀ {Bclip : ℝ} (hBclip : B₀ ≤ Bclip) (hBc : 0 ≤ Bclip)
      {I : ℝ → Type} (ε r C : ∀ L, I L → ℝ) (N : ∀ L, I L → ℕ)
      (q : ∀ L (i : I L), Fin (N L i+1) → ScreeningRadius),
      let geom (L : ℝ) (i : I L) :=
        PhysicalMarkedActivationGeometry (ε L i) (r L i) L (C L i) c β δ strength A (q L i)
      let U (L : ℝ) (i : I L) := clampedScreeningInitial hBc strength (ε L i) (C L i)
        (φ.sample W (ε L i)) (φ.measurable_sample W (ε L i))
      let prob (L : ℝ) (i : I L) := physicalContinuationActivationProbability P L m hm (U L i) (q L i)
      let t (L : ℝ) (i : I L) := scaleFraction (ε L i) c (r L i)
      let halfBound (L : ℝ) (i : I L) := (1/2)*Real.exp (-(ldBudget strength ν (t L i)*L))
      (∀ᶠ L in atTop, ∀ i : I L, geom L i) →
      (∀ (L : ℕ → ℝ) (i : ∀ n : ℕ, I (L n)) (t₀ : ℝ), Tendsto L atTop atTop →
        (∀ n, geom (L n) (i n)) → Tendsto (fun n => ε (L n) (i n)/r (L n) (i n)) atTop (𝓝 0) →
        t₀ ∈ Icc 0 1 → Tendsto (fun n => t (L n) (i n)) atTop (𝓝 t₀) →
        (∀ n, halfBound (L n) (i n) < prob (L n) (i n)) → False) →
      ∀ᶠ L in atTop, ∀ i : I L, prob L i ≤ halfBound L i := by
  obtain ⟨B₀,hB₀,h⟩ := exists_eventually_physicalMarked_activation_half_of_highZoom_uniform
    hTalenti φ W hstrength hcrit hν hν₁ hm hδ hBudget
  refine ⟨B₀,hB₀,?_⟩
  intro Bclip hBclip hBc
  exact h (A := A) hBclip hBc hc hβ

set_option maxHeartbeats 1300000 in
theorem physicalContinuationData_activation_le_half_of_physical
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop) (C : ℝ) {i : ℕ} (hi : i < n)
    {ν c : ℝ} (hRate : rareRate i = ldBudget strength ν (scaleFraction ε c (q ⟨i,hi⟩).radius)) :
    let U := clampedScreeningInitial hB strength ε C ξ hξ
    let d := physicalContinuationData P L m hm hr₀ hα hB strength ε ξ hξ q s f
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
    physicalContinuationActivationProbability P L m hm U (physicalStagePrefix q ⟨i,hi⟩) ≤
      (1/2)*Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ⟨i,hi⟩).radius)*L)) →
    d.activationProbability i ≤ d.rareBound i/2 := by
  intro U d h
  simpa only [d,physicalContinuationData,ContinuationData.rareBound,dif_pos hi,hRate,div_eq_mul_inv,
    one_mul,mul_comm (2:ℝ)⁻¹,neg_mul] using h

end FixedMass

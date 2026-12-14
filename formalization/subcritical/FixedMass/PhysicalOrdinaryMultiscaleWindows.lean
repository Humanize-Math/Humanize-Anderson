import FixedMass.PhysicalRoughWindowExclusion
import FixedMass.PhysicalOrdinaryRareWindow
import FixedMass.PhysicalNonlinearPrefix
import FixedMass.RareRayleighEarlierRadius

/-! Probability estimates for the actual earlier prefixes, transported to
the full physical sample space used for the ordinary threshold observation. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem eventually_exists_physicalOrdinaryRareWindow_on_selected_scales
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (φ : UnitTorusMollifier) (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (d : RareRayleighScales) (ell : ℕ → ℝ) (hEll : Tendsto ell atTop atTop)
    {m B dRare J : ℝ} (hm : 0 < m) (hB : 16 ≤ B) (hJ : J < dRare)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (step : ℕ → ∀ n, Fin (N n)) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (Bclamp ε strength C₀ : ℕ → ℝ) (hBclamp : ∀ n, 0 ≤ Bclamp n) (hε : ∀ n, 0 < ε n) :
    let U (n : ℕ) := clampedScreeningInitial (hBclamp n) (strength n) (ε n) (C₀ n)
      (φ.sample (W n) (ε n)) (φ.measurable_sample (W n) (ε n))
    let Q (j n : ℕ) := q n (step j n)
    let cut (j n : ℕ) := q n ∘ Fin.castLE (step j n).isLt
    let V (j n : ℕ) := physicalScreeningOnProduct m hm (U n) (cut j n ∘ Fin.castSucc)
    (∀ j, Tendsto (fun n ↦ (Q j n).radius/(d.L n)⁻¹) atTop (𝓝 (a j))) →
    (∀ j, ∀ᶠ n in atTop, (Q j n).width = B*(Q j n).radius ∧ (Q j n).width ≤ 8 ∧
      0 < (Q j n).delta ∧ (Q j n).radius/2 ≤ 1) →
    (∀ j, ∀ᶠ n in atTop, physicalScreeningProductLaw (P n) (ell n) (cut j n ∘ Fin.castSucc)
      {p | screeningEnergy m hm (Q j n) (V j n) p 0 < 5*(Q j n).delta} ≤
        ENNReal.ofReal (Real.exp (-(dRare*ell n)))) →
    ∀ j M : ℕ, ∀ᶠ n in atTop, ∃ E : Set (Ω n × (Fin (N n) → UnitTorusCandidate)),
      MeasurableSet E ∧
      physicalScreeningProductLaw (P n) (ell n) (q n) E ≤ ENNReal.ofReal (Real.exp (-(J*ell n))) ∧
      ∀ p ∉ E, ∀ x ∈ Metric.closedBall (0:UnitTorus) ((M:ℝ)*(d.L n)⁻¹),
        physicalScreeningLastJump m hm (U n) (cut j n) (screeningPrefixView (step j n).isLt p) x = 0 := by
  intro U Q cut V hStep hSc hRare j M
  let η := a j/2
  have hη : 0 < η := half_pos (ha j)
  have hη' : η < a j := half_lt_self (ha j)
  let r (n : ℕ) := (d.L n)⁻¹
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hRel : ∀ᶠ n in atTop, η ≤ (Q j n).radius/r n :=
    ((hStep j).eventually (Ioi_mem_nhds hη')).mono fun _ hn ↦ hn.le
  have hExc := hEll.eventually (eventually_exists_physicalOrdinaryRareWindow_exclusion hm hB hη
    (Nat.cast_nonneg M) hJ)
  filter_upwards [hSc j,hRare j,hRel,hExc] with n hn hnRare hnRel hnExc
  have hQ (n : ℕ) : (cut j n (Fin.last (step j n).val)) = Q j n := by
    exact congrArg (q n) (Fin.ext rfl)
  have hCrit : η*r n ≤ (Q j n).radius := by
    exact (le_div_iff₀ (hr n)).1 hnRel
  have h := hnExc φ (W n) (step j n).isLt (q n) (hBclamp n) (hε n) (hr n) (strength n) (C₀ n) 0
  let t := cut j n (Fin.last (step j n).val)
  have hrad : t = Q j n := hQ n
  have hW : t.width = B*t.radius := hrad ▸ hn.1
  have hS : t.width ≤ 8 := hrad ▸ hn.2.1
  have hDel : 0 < t.delta := hrad ▸ hn.2.2.1
  have hHalf : t.radius/2 ≤ 1 := hrad ▸ hn.2.2.2
  have hScale : η*r n ≤ t.radius := hrad ▸ hCrit
  have hRare' : physicalScreeningProductLaw (P n) (ell n) (cut j n ∘ Fin.castSucc)
      {p | screeningEnergy m hm t (V j n) p 0 < 5*t.delta} ≤
        ENNReal.ofReal (Real.exp (-(dRare*ell n))) := hrad ▸ hnRare
  obtain ⟨E,hE,hZero,hMeasure⟩ := h hW hS hDel hHalf hScale hRare'
  exact ⟨E,hE,hMeasure,hZero⟩

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalScreeningRoughWindow_on_schedule_prefix
    {m δ α c A z₁ T Pcost : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) (hPcost : 0 ≤ Pcost) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
      (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
      (φ : UnitTorusMollifier) (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
      {N S s : ℕ → ℕ} {Binit ε r ρ L z₀ strength C₀ : ℕ → ℝ} {M η : ℝ},
      0 ≤ M → 0 < η →
      ∀ (hBinit : ∀ n, 0 ≤ Binit n) (hε : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
        (hρ : ∀ n, 0 < ρ n),
      Tendsto (fun n => ρ n/r n) atTop (𝓝 η) →
      Tendsto L atTop atTop → Tendsto z₀ atTop (𝓝 0) →
      ∀ (q : ∀ n, Fin (S n) → ScreeningRadius) (hs : ∀ n, s n ≤ S n) (z : ℕ → UnitTorus),
      let u (n : ℕ) := q n ∘ Fin.castLE (hs n)
      (∀ᶠ n in atTop, 0 < N n ∧ 0 < L n ∧ 0 ≤ z₀ n ∧ z₀ n ≤ z₁ ∧
        ρ n ≤ r n ∧ ρ n ≤ 1 ∧ 2*Real.pi*ρ n ≤ 1 ∧ 4*(α*(ρ n)^2) ≤ 1 ∧
        ρ n/2 ≤ 1/(N n:ℝ) ∧ 1/(N n:ℝ) ≤ ρ n ∧
        screeningScheduleInputReach (u n)+ε n*φ.radius ≤ T*ρ n) →
      let μ (n : ℕ) := physicalScreeningProductLaw (P n) (L n) (u n)
      let U₀ (n : ℕ) := clampedScreeningInitial (hBinit n) (strength n) (ε n) (C₀ n)
          (φ.sample (W n) (ε n)) (φ.measurable_sample (W n) (ε n))
      let U (n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (u n)
      (∀ᶠ n in atTop, ∀ᵐ p ∂μ n, physicalScreeningGapAt m hm (hρ n) δ ((U n).operator p)) →
      (∀ᶠ n in atTop, let ht := mul_pos hα (sq_pos_of_pos (hρ n))
        let K := cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)
        let V := fun p ↦ effectivePotential K ((U n).operator p)
        ∀ (x : UnitTorus) (v : ℝ), v ∈ Icc (z₀ n) z₁ → (μ n) (physicalRoughKernelGood ht (ρ n) v V x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L n*v^2)))) →
      let Ufull (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hs n)
      ∀ᶠ n in atTop,
        physicalScreeningProductLaw (P n) (L n) (q n) {p | C*(physicalRoughPolyLog η M)^4 <
          ∑ i ∈ physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M,
            (physicalScreeningRoughCell hm hα (hρ n) (Ufull n) (unitCoarseGridCentre (N n) i) p)^2} ≤
        ENNReal.ofReal (Real.exp (-((Pcost+1)*L n))) := by
  obtain ⟨C,hC,hWin⟩ := exists_eventually_physicalScreeningRoughWindow_exclusion hm hδ hα hc hA hz₁ hT hPcost
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W N S s Binit ε r ρ L z₀ strength C₀ M η hM hη hBinit hε hr hρ hRel hL hz₀ q hs z u hSc μ U₀ U hGap hTail Ufull
  have h := hWin P φ W (N := N) hM hη hBinit hε hr hρ hRel hL hz₀ u z hSc hGap hTail
  filter_upwards [h] with n hn
  let I := physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M
  let F (i : Fin 4 → Fin (N n)) := unitCoarseGridCentre (N n) i
  let E := {p | C*(physicalRoughPolyLog η M)^4 <
    ∑ i ∈ I, (physicalScreeningRoughCell hm hα (hρ n) (U n) (F i) p)^2}
  let π := screeningPrefixView (Ω := Ω n) (hs n)
  have hE : MeasurableSet E := measurableSet_physicalScreeningRoughCell_square_sum_gt hm hα (hρ n) (U n) F I _
  have hπ := measurePreserving_screeningPrefixView (P n) (L n) (hs n) (q n)
  change physicalScreeningProductLaw (P n) (L n) (q n) (π ⁻¹' E) ≤ _
  rw [hπ.measure_preimage hE.nullMeasurableSet]
  exact hn

end FixedMass

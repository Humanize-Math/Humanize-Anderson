import FixedMass.PhysicalCoupledPoissonSupplyLaw
import FixedMass.PhysicalCoupledPoissonCanonicalTests
import FixedMass.ScreeningSupplyLaw

/-! Deterministic centering and the original noise probe are preserved
when placing the screened nonreal phase on the common sample space. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ContinuousMap FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonCentered_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem tendsto_det_realPhase_mul_sub {I : Type*} {l : Filter I}
    (d : I → ℝ) {O T : I → ℂ} (h : Tendsto (fun i ↦ O i-T i) l (𝓝 0)) :
    Tendsto (fun i ↦ Complex.exp ((d i : ℂ)*Complex.I)*O i-
      Complex.exp ((d i : ℂ)*Complex.I)*T i) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_det_realPhase_mul_sub_eq] using tendsto_zero_iff_norm_tendsto_zero.mp h

theorem fixedMassResolventPhase_expectation_add_offset
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) (z : ℂ) (g : ℝ)
    (s : Finset J) (w : J → ℝ) (f : J → UnitTorusL2)
    (ξ : Ω → C(UnitTorus, ℂ)) (η : Ω → ℝ) (d : ℝ) :
    (∫ p, fixedMassResolventPhase m hm strength ε counterterm z g s w f (ξ p,η p+d) ∂P) =
      Complex.exp ((d : ℂ)*Complex.I) * (∫ p, fixedMassResolventPhase m hm strength ε counterterm z g s w f (ξ p,η p) ∂P) := by
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p ↦
    fixedMassResolventPhase_add_offset m hm strength ε counterterm z g s w f (ξ p,η p) d)

set_option maxHeartbeats 800000 in
theorem TerminalOperatorInput.nonrealPhase_eq_centered_weightedSchedulePhase
    {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : I → ℕ} (L : I → ℝ) (q : ∀ i, Fin (n i) → ScreeningRadius) (i : I) {l : Filter I}
    {m : ℝ} {hm : 0 < m} (U : ScreeningPotentialSection Ω)
    (data : TerminalOperatorInput (P.prod (screeningSupply L q)) l m hm)
    (g : I → ℝ) (s : Finset J) (f : J → UnitTorusL2) (η : I → Ω → ℝ) (hη : Measurable (η i))
    (d : I → ℝ)
    (hU : ∀ p, data.U i p = (physicalScreeningOnProduct m hm U (q i)).operator (p.1,p.2 i)) :
    data.nonrealPhase g s f (fun k p ↦ η k p.1+d k) i =
      Complex.exp ((d i : ℂ)*Complex.I) * physicalWeightedSchedulePhase P m hm U (q i) (g i^2) (g i) s f (L i)
        (fun p ↦ Complex.exp ((η i p : ℂ)*Complex.I)) := by
  let β (p : Ω) := Complex.exp ((η i p : ℂ)*Complex.I)
  have hβ : Measurable β := (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)).measurable.comp hη
  rw [physicalWeightedSchedulePhase_eq_supply_integral L q i m hm U (g i^2) (g i) s f β hβ,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [TerminalOperatorInput.nonrealPhase,terminalTrace,physicalScreeningPhaseReadout,hU p,
    ScreeningPotentialSection.operator_reindex,β,Complex.ofReal_inv,Complex.ofReal_add,add_mul,
    Complex.exp_add,mul_assoc]
  ac_rfl

set_option maxHeartbeats 1300000 in
theorem canonicalOriginalComplexPhase_pullback_eq
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ξ)
    {π : Ξ → Ω} (hπ : MeasurePreserving π (Q : Measure Ξ) (P : Measure Ω))
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    canonicalOriginalComplexPhase Q (W.pullback hπ) (W'.pullback hπ)
      (fun f g ↦ W.indepFun_evaluate_pullback W' hπ (hind f g)) φ m hm strength C t ε =
      canonicalOriginalComplexPhase P W W' hind φ m hm strength C t ε := by
  let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
  let ℓ := M.noiseDirection t
  let f (i : Fin n) := (M.probe i).test
  let g := coupling strength ε
  let I := originalResolventCentering m hm strength ε Finset.univ t f
  let F (ω : Ω) := fixedMassResolventPhase m hm strength ε (C ε) ((g^2 : ℝ)*Complex.I)
    g Finset.univ t f (φ.sample W ε ω,W.evaluate ℓ ω+I)
  have hFM : Measurable F := (measurable_fixedMassResolventPhase m hm strength ε (C ε) _ g Finset.univ t f).comp
    ((φ.measurable_sample W ε).prodMk ((W.measurable_evaluate ℓ).add_const I))
  have hMap := integral_map (μ := (Q : Measure Ξ)) hπ.measurable.aemeasurable hFM.aestronglyMeasurable
  rw [hπ.map_eq] at hMap
  change (∫ p, fixedMassResolventPhase m hm strength ε (C ε) ((g^2 : ℝ)*Complex.I)
    g Finset.univ t f (φ.sample (W.pullback hπ) ε p,W.evaluate ℓ (π p)+I) ∂(Q : Measure Ξ)) =
      ∫ p, F p ∂(P : Measure Ω)
  rw [hMap]
  apply integral_congr_ae
  filter_upwards [φ.ae_sample_pullback W hπ hε] with p hp
  change φ.sample (W.pullback hπ) ε p = φ.sample W ε (π p) at hp
  unfold F
  rw [hp]

set_option maxHeartbeats 1700000 in
theorem tendsto_canonicalOriginalComplexPhase_sub_screeningSupply_nonrealPhase
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ)
    {N : ℝ → ℕ} (L : ℝ → ℝ) (q : ∀ ε, Fin (N ε) → ScreeningRadius)
    (U : ℝ → ScreeningPotentialSection Ω)
    (data : TerminalOperatorInput ((P : Measure Ω).prod (screeningSupply L q)) cutoffFilter m hm)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ht : ∀ i, 0 ≤ t i) :
    let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
    let ℓ := M.noiseDirection t
    let f := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
    let g (ε : ℝ) := coupling strength ε
    let π := measurePreserving_screeningSupply_original L q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply L q),inferInstance⟩
    let V := W.pullback π
    let V' := W'.pullback π
    let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
      fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
    (∀ᶠ ε in cutoffFilter, ∀ p,
      data.U ε p = (physicalScreeningOnProduct m hm (U ε) (q ε)).operator (p.1,p.2 ε)) →
    Tendsto (fun ε ↦ (∫ p, fixedMassResolventPhase m hm strength ε (C ε) ((g ε^2 : ℝ)*Complex.I)
      (g ε) Finset.univ (fun _ ↦ 1) f (φ.sample W ε p,W.evaluate ℓ p) ∂(P : Measure Ω)) -
      physicalWeightedSchedulePhase (P : Measure Ω) m hm (U ε) (q ε) (g ε^2) (g ε) Finset.univ f (L ε)
        (fun p ↦ Complex.exp ((W.evaluate ℓ p : ℂ)*Complex.I))) cutoffFilter (𝓝 0) →
    Tendsto (fun ε ↦ canonicalOriginalComplexPhase Q V V' hV φ m hm strength C t ε -
      data.nonrealPhase g Finset.univ (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
        (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) cutoffFilter (𝓝 0) := by
  intro M ℓ f g π Q V V' hV hU hPhase
  let d (ε : ℝ) := originalResolventCentering m hm strength ε Finset.univ t (fun i ↦ (M.probe i).test)
  have h := tendsto_det_realPhase_mul_sub d hPhase
  apply h.congr'
  filter_upwards [hU,self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hUε hε
  have hel : 0 < ε := hε
  rw [canonicalOriginalComplexPhase_pullback_eq P Q π W W' hind φ m hm strength C t hel]
  have hOriginal : canonicalOriginalComplexPhase P W W' hind φ m hm strength C t ε =
      Complex.exp ((d ε : ℂ)*Complex.I) * (∫ p,
        fixedMassResolventPhase m hm strength ε (C ε) ((g ε^2 : ℝ)*Complex.I) (g ε) Finset.univ (fun _ ↦ 1)
          f (φ.sample W ε p,W.evaluate ℓ p) ∂(P : Measure Ω)) := by
    unfold canonicalOriginalComplexPhase
    rw [fixedMassResolventPhase_expectation_add_offset]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun p ↦ fixedMassResolventPhase_absorb_nonneg_weights m hm strength ε (C ε)
      ((g ε^2 : ℝ)*Complex.I) (g ε) Finset.univ t (fun i ↦ (M.probe i).test) (fun i _ ↦ ht i)
      (φ.sample W ε p,W.evaluate ℓ p)
  have hTerminal := data.nonrealPhase_eq_centered_weightedSchedulePhase L q ε (U ε) g Finset.univ f
    (fun _ ↦ W.evaluate ℓ) (W.measurable_evaluate ℓ) d hUε
  rw [hOriginal]
  change _ = _ - data.nonrealPhase g Finset.univ f (fun k p ↦ W.evaluate ℓ p.1+d k) ε
  rw [hTerminal]

set_option maxHeartbeats 1700000 in
theorem tendsto_canonicalOriginalDiagonalComplexPhase_sub_screeningSupply_nonrealPhase
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : ℝ) (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ)
    {N : ℝ → ℕ} (L : ℝ → ℝ) (q : ∀ ε, Fin (N ε) → ScreeningRadius)
    (U : ℝ → ScreeningPotentialSection Ω)
    (data : TerminalOperatorInput ((P : Measure Ω).prod (screeningSupply L q)) cutoffFilter m hm)
    (f : UnitTorusRapidCoefficientSpace) :
    let F (_ : Fin 1) := (unitTorusRapidPhysicalProbe m hm f).test
    let g (ε : ℝ) := coupling strength ε
    let π := measurePreserving_screeningSupply_original L q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply L q),inferInstance⟩
    let V := W.pullback π
    (∀ᶠ ε in cutoffFilter, ∀ p,
      data.U ε p = (physicalScreeningOnProduct m hm (U ε) (q ε)).operator (p.1,p.2 ε)) →
    Tendsto (fun ε ↦ (∫ p, fixedMassResolventPhase m hm strength ε (C ε) ((g ε^2 : ℝ)*Complex.I)
      (g ε) Finset.univ (fun _ ↦ 1) F (φ.sample W ε p,W.evaluate 0 p) ∂(P : Measure Ω)) -
      physicalWeightedSchedulePhase (P : Measure Ω) m hm (U ε) (q ε) (g ε^2) (g ε) Finset.univ F (L ε)
        (fun p ↦ Complex.exp ((W.evaluate 0 p : ℂ)*Complex.I))) cutoffFilter (𝓝 0) →
    Tendsto (fun ε ↦ canonicalOriginalDiagonalComplexPhase Q V φ m hm strength C f ε -
      data.nonrealPhase g Finset.univ F (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) cutoffFilter (𝓝 0) := by
  intro F g π Q V hU hPhase
  let d (ε : ℝ) := originalResolventCentering m hm strength ε Finset.univ (fun _ ↦ 1) F
  have h := tendsto_det_realPhase_mul_sub d hPhase
  apply h.congr'
  filter_upwards [hU,self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hUε hε
  have hel : 0 < ε := hε
  let H (p : Ω) := fixedMassResolventPhase m hm strength ε (C ε) ((g ε^2 : ℝ)*Complex.I)
    (g ε) Finset.univ (fun _ ↦ 1) F (φ.sample W ε p,W.evaluate 0 p+d ε)
  have hHM : Measurable H := (measurable_fixedMassResolventPhase m hm strength ε (C ε) _ (g ε) Finset.univ
    (fun _ ↦ 1) F).comp ((φ.measurable_sample W ε).prodMk ((W.measurable_evaluate 0).add_const (d ε)))
  have hMap := integral_map (μ := (Q : Measure _)) π.measurable.aemeasurable hHM.aestronglyMeasurable
  change (∫ y, H y ∂((P : Measure Ω).prod (screeningSupply L q)).map Prod.fst) =
    ∫ p : Ω × (∀ e, Fin (N e) → UnitTorusCandidate), H p.1 ∂(Q : Measure _) at hMap
  rw [π.map_eq] at hMap
  have hPull : canonicalOriginalDiagonalComplexPhase Q V φ m hm strength C f ε = ∫ p, H p ∂(P : Measure Ω) := by
    rw [hMap]
    apply integral_congr_ae
    filter_upwards [φ.ae_sample_pullback W π hel] with p hp
    change φ.sample V ε p = φ.sample W ε p.1 at hp
    change fixedMassResolventPhase m hm strength ε (C ε) ((g ε^2 : ℝ)*Complex.I)
      (g ε) Finset.univ (fun _ ↦ 1) F (φ.sample V ε p,W.evaluate 0 p.1+d ε) = H p.1
    unfold H
    rw [hp]
  have hOriginal : (∫ p, H p ∂(P : Measure Ω)) = Complex.exp ((d ε : ℂ)*Complex.I) *
      (∫ p, fixedMassResolventPhase m hm strength ε (C ε) ((g ε^2 : ℝ)*Complex.I)
        (g ε) Finset.univ (fun _ ↦ 1) F (φ.sample W ε p,W.evaluate 0 p) ∂(P : Measure Ω)) :=
    fixedMassResolventPhase_expectation_add_offset m hm strength ε (C ε) _ (g ε) Finset.univ (fun _ ↦ 1) F
      (φ.sample W ε) (W.evaluate 0) (d ε)
  have hTerminal := data.nonrealPhase_eq_centered_weightedSchedulePhase L q ε (U ε) g Finset.univ F
    (fun _ ↦ W.evaluate 0) (W.measurable_evaluate 0) d hUε
  rw [hPull,hOriginal]
  change _ = _ - data.nonrealPhase g Finset.univ F (fun k p ↦ W.evaluate 0 p.1+d k) ε
  rw [hTerminal]

end
end FixedMass

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.TietzeExtension

namespace FixedMass

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped ENNReal Topology

variable {E F ι : Type*} [TopologicalSpace E] [T2Space E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [T2Space F] [NormalSpace F]
  [MeasurableSpace F] [BorelSpace F]

omit [T2Space E] in
private theorem compact_test_integral_error {K : Set E} (hK : MeasurableSet K)
    (f g : E →ᵇ ℝ) (hNorm : ‖g‖ ≤ ‖f‖) (hEq : ∀ x ∈ K, g x = f x)
    (μ : ProbabilityMeasure E) :
    dist (∫ x, g x ∂(μ : Measure E)) (∫ x, f x ∂(μ : Measure E)) ≤
      (2 * ‖f‖) * ((μ : Measure E) Kᶜ).toReal := by
  have hg := integrable (μ : Measure E) g
  have hf := integrable (μ : Measure E) f
  have hZero : (∫ x in K, g x - f x ∂(μ : Measure E)) = 0 := by
    rw [setIntegral_congr_fun hK (g := fun _ => 0)]
    · simp
    · intro x hx
      exact sub_eq_zero.mpr (hEq x hx)
  have hPoint (x : E) : ‖g x - f x‖ ≤ 2 * ‖f‖ := by
    calc
      _ ≤ ‖g x‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add ((norm_coe_le_norm g x).trans hNorm) (norm_coe_le_norm f x)
      _ = _ := (two_mul _).symm
  rw [dist_eq_norm, ← integral_sub hg hf]
  simpa only [hZero, sub_zero, Measure.real_def, mul_comm] using
    norm_integral_sub_setIntegral_le (Eventually.of_forall hPoint) hK (hg.sub hf)

/-- Compact containment lifts a weak limit under a continuous injective map to
a weak limit on the original space. In the fixed-mass argument the map collects
Fourier coordinates. Compactness makes its restriction a closed embedding, so
Tietze extension supplies bounded continuous tests on the coordinate space. -/
theorem probabilityMeasure_tendsto_of_compact_pushforward {l : Filter ι}
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    {π : E → F} (hπ : Continuous π) (hInj : Function.Injective π)
    (hTight : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set E, IsCompact K ∧ (ν : Measure E) Kᶜ ≤ δ ∧
      ∀ᶠ i in l, (μ i : Measure E) Kᶜ ≤ δ)
    (hLaw : Tendsto (fun i => (μ i).map hπ.measurable.aemeasurable) l
      (𝓝 (ν.map hπ.measurable.aemeasurable))) : Tendsto μ l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (2 * ‖f‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hν, hμ⟩ := hTight (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : C(K, F) := ⟨fun x => π x, hπ.comp continuous_subtype_val⟩
  have he : Topology.IsClosedEmbedding e :=
    e.continuous.isClosedEmbedding (hInj.comp Subtype.val_injective)
  obtain ⟨g, hg, hge⟩ := exists_extension_norm_eq_of_isClosedEmbedding' (f.restrict K) e he
  let gπ := g.compContinuous ⟨π, hπ⟩
  have hgπ : ‖gπ‖ ≤ ‖f‖ := by
    refine (norm_compContinuous_le _ _).trans ?_
    rw [hg]
    exact norm_compContinuous_le _ _
  have hEq (x : E) (hx : x ∈ K) : gπ x = f x :=
    DFunLike.congr_fun hge ⟨x, hx⟩
  have hLift (P : ProbabilityMeasure E) :
      (∫ y, g y ∂(P.map hπ.measurable.aemeasurable : Measure F)) =
        ∫ x, gπ x ∂(P : Measure E) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hπ.measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    rfl
  have hG := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLaw g
  simp_rw [hLift] at hG
  have hErr (P : ProbabilityMeasure E) (hP : (P : Measure E) Kᶜ ≤ ENNReal.ofReal δ) :
      dist (∫ x, gπ x ∂(P : Measure E)) (∫ x, f x ∂(P : Measure E)) ≤ ε / 4 := by
    refine (compact_test_integral_error hK.isClosed.measurableSet f gπ hgπ hEq P).trans ?_
    have hTail := ENNReal.toReal_le_of_le_ofReal hδ.le hP
    calc
      _ ≤ 2 * ‖f‖ * δ := mul_le_mul_of_nonneg_left hTail (by positivity)
      _ ≤ ε / 4 := by
        dsimp only [δ]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg f]
  filter_upwards [hμ, Metric.tendsto_nhds.mp hG (ε / 2) (by positivity)] with i hi hgi
  calc
    _ ≤ dist (∫ x, f x ∂(μ i : Measure E)) (∫ x, gπ x ∂(μ i : Measure E)) +
        (dist (∫ x, gπ x ∂(μ i : Measure E)) (∫ x, gπ x ∂(ν : Measure E)) +
          dist (∫ x, gπ x ∂(ν : Measure E)) (∫ x, f x ∂(ν : Measure E))) :=
      (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ < ε := by
      rw [dist_comm (∫ x, f x ∂(μ i : Measure E)) (∫ x, gπ x ∂(μ i : Measure E))]
      linarith only [hErr (μ i) hi, hgi, hErr ν hν]

/-- Restriction to the first `n` coordinates of a real sequence. -/
def finiteCoordinates (n : ℕ) (x : ℕ → ℝ) (j : Fin n) : ℝ := x j

theorem continuous_finiteCoordinates (n : ℕ) : Continuous (finiteCoordinates n) :=
  continuous_pi fun j => continuous_apply (j : ℕ)

private theorem finiteCoordinates_basis {U : Set (ℕ → ℝ)} (hU : IsOpen U)
    {x : ℕ → ℝ} (hx : x ∈ U) :
    ∃ (n : ℕ) (O : Set (Fin n → ℝ)), IsOpen O ∧ finiteCoordinates n x ∈ O ∧
      finiteCoordinates n ⁻¹' O ⊆ U := by
  classical
  have h := hU.mem_nhds hx
  rw [nhds_pi] at h
  obtain ⟨I, S, hS, hsub⟩ := Filter.mem_pi'.mp h
  choose V hVS hV hxV using fun i => mem_nhds_iff.mp (hS i)
  let n := I.sup id + 1
  let O : Set (Fin n → ℝ) := univ.pi (fun j => if (j : ℕ) ∈ I then V j else univ)
  refine ⟨n, O, isOpen_set_pi finite_univ (fun j _ => ?_), ?_, ?_⟩
  · split_ifs
    · exact hV j
    · exact isOpen_univ
  · intro j _
    change x j ∈ if (j : ℕ) ∈ I then V j else univ
    split_ifs
    · exact hxV j
    · exact mem_univ _
  · intro y hy
    apply hsub
    intro j hj
    have hjI : j ∈ I := hj
    let k : Fin n := ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) hjI)⟩
    have hmem := hy k (mem_univ k)
    exact hVS j (by simpa [k, hjI, finiteCoordinates] using hmem)

/-- The product law of a countable real family is determined asymptotically by
the laws of its finite coordinate projections, along any countably generated
filter. An open event is an increasing union of open cylinder events. -/
theorem probabilityMeasure_tendsto_of_finite_coordinates {l : Filter ι}
    [l.IsCountablyGenerated] {μ : ι → ProbabilityMeasure (ℕ → ℝ)}
    {ν : ProbabilityMeasure (ℕ → ℝ)}
    (hLaw : ∀ n : ℕ, Tendsto
      (fun i => (μ i).map (continuous_finiteCoordinates n).measurable.aemeasurable) l
      (𝓝 (ν.map (continuous_finiteCoordinates n).measurable.aemeasurable))) :
    Tendsto μ l (𝓝 ν) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf
  intro U hU
  let A (n : ℕ) : Set (Fin n → ℝ) :=
    ⋃ O : { O : Set (Fin n → ℝ) // IsOpen O ∧ finiteCoordinates n ⁻¹' O ⊆ U }, O.1
  let V (n : ℕ) : Set (ℕ → ℝ) := finiteCoordinates n ⁻¹' A n
  have hA n : IsOpen (A n) := isOpen_iUnion fun O => O.2.1
  have hVU n : V n ⊆ U := by
    intro x hx
    obtain ⟨O, hO⟩ := mem_iUnion.mp hx
    exact O.2.2 hO
  have hV : Monotone V := by
    intro n m hnm x hx
    let narrow (z : Fin m → ℝ) (j : Fin n) : ℝ := z (Fin.castLE hnm j)
    have hnarrow : Continuous narrow := continuous_pi fun j => continuous_apply (Fin.castLE hnm j)
    obtain ⟨O, hO⟩ := mem_iUnion.mp hx
    have hpre : finiteCoordinates m ⁻¹' (narrow ⁻¹' O.1) ⊆ U := O.2.2
    exact mem_iUnion.mpr ⟨⟨narrow ⁻¹' O.1, O.2.1.preimage hnarrow, hpre⟩, hO⟩
  have hcover : ⋃ n, V n = U := by
    refine Subset.antisymm (iUnion_subset hVU) ?_
    intro x hx
    obtain ⟨n, O, hO, hmem, hsub⟩ := finiteCoordinates_basis hU hx
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨O, hO, hsub⟩, hmem⟩⟩
  have hlim n : (ν : Measure (ℕ → ℝ)) (V n) ≤
      atTop.liminf (fun i => (μ (u i) : Measure (ℕ → ℝ)) (V n)) := by
    have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ((hLaw n).comp hu) (hA n)
    simpa only [V, ProbabilityMeasure.map_apply', (hA n).measurableSet, Function.comp_def] using hl
  have hEnn : (ν : Measure (ℕ → ℝ)) U ≤ atTop.liminf (fun i => (μ (u i) : Measure (ℕ → ℝ)) U) := by
    rw [← hcover, hV.measure_iUnion] at ⊢
    exact iSup_le fun n => (hlim n).trans <|
      liminf_le_liminf (.of_forall fun _ => measure_mono (subset_iUnion V n))
  have hcoe : ENNReal.ofNNReal (atTop.liminf fun i => μ (u i) U) =
      atTop.liminf (fun i => (μ (u i) : Measure (ℕ → ℝ)) U) := by
    conv_rhs => simp only [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono
      (fun i => μ (u i) U) ENNReal.continuous_coe.continuousAt ?_ ?_
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  change ν U ≤ atTop.liminf (fun i => μ (u i) U)
  apply ENNReal.coe_le_coe.mp
  rwa [hcoe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

omit [T2Space E] [MeasurableSpace E] [BorelSpace E] in
/-- Compact containment of the two marginals yields compact containment of
their joint laws. The argument allows arbitrary dependence in each joint law. -/
theorem probabilityMeasure_compact_containment_prod {G : Type*} [TopologicalSpace G]
    [MeasurableSpace (E × G)] {l : Filter ι} {μ : ι → ProbabilityMeasure (E × G)}
    {ν : ProbabilityMeasure (E × G)}
    (hFst : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set E, IsCompact K ∧
      (ν : Measure (E × G)) (Prod.fst ⁻¹' Kᶜ) ≤ δ ∧
      ∀ᶠ i in l, (μ i : Measure (E × G)) (Prod.fst ⁻¹' Kᶜ) ≤ δ)
    (hSnd : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set G, IsCompact K ∧
      (ν : Measure (E × G)) (Prod.snd ⁻¹' Kᶜ) ≤ δ ∧
      ∀ᶠ i in l, (μ i : Measure (E × G)) (Prod.snd ⁻¹' Kᶜ) ≤ δ) :
    ∀ δ > (0 : ℝ≥0∞), ∃ K : Set (E × G), IsCompact K ∧ (ν : Measure (E × G)) Kᶜ ≤ δ ∧
      ∀ᶠ i in l, (μ i : Measure (E × G)) Kᶜ ≤ δ := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨K, hK, hνK, hμK⟩ := hFst _ hhalf
  obtain ⟨L, hL, hνL, hμL⟩ := hSnd _ hhalf
  have hUnion (P : Measure (E × G)) (hPK : P (Prod.fst ⁻¹' Kᶜ) ≤ δ / 2)
      (hPL : P (Prod.snd ⁻¹' Lᶜ) ≤ δ / 2) : P (K ×ˢ L)ᶜ ≤ δ := by
    rw [Set.compl_prod_eq_union]
    refine (measure_union_le _ _).trans ?_
    rw [← δ.add_halves]
    exact add_le_add ((measure_mono (prod_subset_preimage_fst _ _)).trans hPK)
      ((measure_mono (prod_subset_preimage_snd _ _)).trans hPL)
  refine ⟨K ×ˢ L, hK.prod hL, hUnion ν hνK hνL, ?_⟩
  filter_upwards [hμK, hμL] with i hiK hiL
  exact hUnion (μ i) hiK hiL

end FixedMass

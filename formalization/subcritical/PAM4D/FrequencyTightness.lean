import PAM4D.FiniteRankTightness
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tightness of square-integrable Fourier fields

The approximants replace the field by its value at one point of each
cell of a finite measurable frequency partition.
-/

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

noncomputable section
namespace PAM4D

variable {F Ω ι : Type*} [MeasurableSpace F] [MeasurableSpace Ω]
variable {ν : Measure F}

theorem lp_two_lintegral {E : Type*} [NormedAddCommGroup E] (x : Lp E 2 ν) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∫⁻ p, ENNReal.ofReal (‖x p‖ ^ 2) ∂ν := by
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

private theorem lp_two_norm_sub_of_representatives (x y : Lp ℂ 2 ν) {f g : F → ℂ}
    (hx : ⇑x =ᵐ[ν] f) (hy : ⇑y =ᵐ[ν] g) :
    ENNReal.ofReal (‖x - y‖ ^ 2) = ∫⁻ p, ENNReal.ofReal (‖f p - g p‖ ^ 2) ∂ν := by
  rw [lp_two_lintegral]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub x y, hx, hy] with p hp hpf hpg
  simp only [hp, Pi.sub_apply, hpf, hpg]

private theorem lp_coeFn_sum {J : Type*} (s : Finset J) (e : J → Lp ℂ 2 ν) :
    (⇑(∑ j ∈ s, e j) : F → ℂ) =ᵐ[ν] fun p ↦ ∑ j ∈ s, e j p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ 2 ν)
  | insert j s hj hs =>
      rw [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (e j) (∑ k ∈ s, e k), hs] with p hp hsp
      simp only [hp, Pi.add_apply, hsp, Finset.sum_insert hj]

/-- Approximate a jointly measurable field by cell representatives.
The discarded complement contributes its actual integrated mean square. -/
theorem frequencyPartition_meanSquare [SFinite ν] {J : Type*} [Fintype J] (μ : Measure Ω) [SFinite μ]
    (U : J → Set F) (c : J → F) (hU : ∀ j, MeasurableSet (U j))
    (hUFin : ∀ j, ν (U j) ≠ ⊤) (hDisj : Pairwise (onFun Disjoint U))
    (f : Ω → F → ℂ) (hf : Measurable (uncurry f))
    (X : Ω → Lp ℂ 2 ν) (hX : ∀ ω, ⇑(X ω) =ᵐ[ν] f ω) :
    let b (j : J) := indicatorConstLp 2 (hU j) (hUFin j) (1 : ℂ)
    let Y (ω : Ω) : Lp ℂ 2 ν := ∑ j, f ω (c j) • b j
    (∫⁻ ω, ENNReal.ofReal (‖X ω - Y ω‖ ^ 2) ∂μ) =
      (∫⁻ p in (⋃ j, U j)ᶜ, ∫⁻ ω, ENNReal.ofReal (‖f ω p‖ ^ 2) ∂μ ∂ν) +
        ∑ j, ∫⁻ p in U j, ∫⁻ ω, ENNReal.ofReal (‖f ω p - f ω (c j)‖ ^ 2) ∂μ ∂ν := by
  classical
  intro b Y
  let g (ω : Ω) (p : F) := ∑ j, (U j).indicator (fun _ ↦ f ω (c j)) p
  have hgMeas : Measurable (uncurry g) := by
    apply Finset.measurable_sum
    intro j _
    have hfj : Measurable (fun z : Ω × F ↦ f z.1 (c j)) :=
      hf.comp (measurable_fst.prodMk measurable_const)
    have hj := hfj.indicator ((hU j).preimage measurable_snd)
    simpa only [uncurry, g, indicator_apply, mem_preimage] using hj
  have hg (ω : Ω) : ⇑(Y ω) =ᵐ[ν] g ω := by
    have hEach (j : J) : ⇑(f ω (c j) • b j) =ᵐ[ν] (U j).indicator (fun _ ↦ f ω (c j)) := by
      filter_upwards [Lp.coeFn_smul (f ω (c j)) (b j),
        indicatorConstLp_coeFn (s := U j) (hs := hU j) (hμs := hUFin j) (c := (1 : ℂ))] with p hp hi
      change b j p = _ at hi
      by_cases h : p ∈ U j
      · simp only [hp, Pi.smul_apply, hi, indicator_of_mem h, smul_eq_mul, mul_one]
      · simp only [hp, Pi.smul_apply, hi, indicator_of_not_mem h, smul_zero]
    refine (lp_coeFn_sum Finset.univ _).trans ?_
    filter_upwards [ae_all_iff.mpr hEach] with p hp
    exact Finset.sum_congr rfl fun j _ ↦ hp j
  have hgOn (j : J) (p : F) (hp : p ∈ U j) (ω : Ω) : g ω p = f ω (c j) := by
    unfold g
    rw [Finset.sum_eq_single j, indicator_of_mem hp]
    · intro k _ hkj
      exact indicator_of_not_mem (fun hk ↦ Set.disjoint_left.mp (hDisj hkj) hk hp) _
    · simp
  have hgOff (p : F) (hp : p ∈ (⋃ j, U j)ᶜ) (ω : Ω) : g ω p = 0 := by
    unfold g
    exact Finset.sum_eq_zero fun j _ ↦ indicator_of_not_mem
      (fun hj ↦ hp (mem_iUnion_of_mem j hj)) _
  simp_rw [lp_two_norm_sub_of_representatives _ _ (hX _) (hg _)]
  have hm : AEMeasurable (uncurry fun ω p ↦ ENNReal.ofReal (‖f ω p - g ω p‖ ^ 2)) (μ.prod ν) :=
    ((hf.sub hgMeas).norm.pow_const 2).ennreal_ofReal.aemeasurable
  rw [lintegral_lintegral_swap hm, ← lintegral_add_compl _ (MeasurableSet.iUnion hU), add_comm,
    lintegral_iUnion hU hDisj, tsum_fintype]
  congr 1
  · apply setLIntegral_congr_fun (MeasurableSet.iUnion hU).compl
    exact .of_forall fun p hp ↦ by simp only [hgOff p hp, sub_zero]
  · apply Finset.sum_congr rfl
    intro j _
    apply setLIntegral_congr_fun (hU j)
    exact .of_forall fun p hp ↦ by simp only [hgOn j p hp]

section CompactFrequency

variable [SFinite ν] [MetricSpace F] [BorelSpace F]
variable [MeasurableSpace (Lp ℂ 2 ν)] [BorelSpace (Lp ℂ 2 ν)]
variable [MeasurableSub₂ (Lp ℂ 2 ν)] [MeasurableAdd₂ (Lp ℂ 2 ν)]

/-- Tightness in the Fourier Hilbert space follows from a uniform
second moment, vanishing frequency tails, and local mean-square
continuity. The metric on frequency space may include discrete modes. -/
theorem isTightMeasureSet_of_frequency_meanSquare (μ : ι → Measure Ω) [∀ i, SFinite (μ i)]
    (f : ι → Ω → F → ℂ) (hf : ∀ i, Measurable (uncurry (f i)))
    (X : ι → Ω → Lp ℂ 2 ν) (hX : ∀ i, Measurable (X i))
    (hrepr : ∀ i ω, ⇑(X i ω) =ᵐ[ν] f i ω)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hMom : ∀ i, (∫⁻ p, ∫⁻ ω, ENNReal.ofReal (‖f i ω p‖ ^ 2) ∂μ i ∂ν) ≤ B)
    (hTail : ∀ ε > 0, ∃ K : Set F, IsCompact K ∧ ν K < ⊤ ∧
      ∀ i, (∫⁻ p in Kᶜ, ∫⁻ ω, ENNReal.ofReal (‖f i ω p‖ ^ 2) ∂μ i ∂ν) ≤ ε)
    (hOsc : ∀ K : Set F, IsCompact K → ∀ ε > (0 : ℝ≥0∞), ∃ r > (0 : ℝ),
      ∀ i p q, p ∈ K → q ∈ K → dist p q < r →
        (∫⁻ ω, ENNReal.ofReal (‖f i ω p - f i ω q‖ ^ 2) ∂μ i) ≤ ε) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  classical
  have hApprox (δ : ℝ≥0∞) (hδ : 0 < δ) :
      ∃ (S : Submodule ℝ (Lp ℂ 2 ν)) (Y : ι → Ω → Lp ℂ 2 ν),
        FiniteDimensional ℝ S ∧ (∀ i, Measurable (Y i)) ∧ (∀ i ω, Y i ω ∈ S) ∧
        ∀ i, (∫⁻ ω, ENNReal.ofReal (‖X i ω - Y i ω‖ ^ 2) ∂μ i) ≤ δ := by
    have hHalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
    obtain ⟨K, hK, hKμ, hTailK⟩ := hTail (δ / 2) hHalf
    have hDen : ν K + 1 ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hKμ, ENNReal.one_lt_top⟩).ne
    have hDenPos : ν K + 1 ≠ 0 := (zero_lt_one.trans_le (le_add_of_nonneg_left bot_le)).ne'
    let e := (δ / 2) / (ν K + 1)
    have he : 0 < e := ENNReal.div_pos hHalf.ne' hDen
    obtain ⟨r, hr, hOscK⟩ := hOsc K hK e he
    obtain ⟨C, hCK, hC, hcover⟩ := hK.finite_cover_balls hr
    letI : Fintype C := hC.fintype
    let n := Fintype.card C
    let c (j : Fin n) : F := ((Fintype.equivFin C).symm j : C).val
    have hc (j : Fin n) : c j ∈ C := ((Fintype.equivFin C).symm j).property
    let V (j : Fin n) := K ∩ ball (c j) r
    have hV : (⋃ j, V j) = K := by
      apply Subset.antisymm
      · exact iUnion_subset fun _ ↦ inter_subset_left
      · intro p hp
        obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hcover hp)
        refine mem_iUnion.mpr ⟨Fintype.equivFin C ⟨q, hq⟩, hp, ?_⟩
        simpa only [c, Equiv.symm_apply_apply] using hpq
    let U := disjointed V
    have hUK (j : Fin n) : U j ⊆ K := (disjointed_subset V j).trans inter_subset_left
    have hU (j : Fin n) : MeasurableSet (U j) := by
      dsimp only [U]
      rw [disjointed_eq_inter_compl]
      exact (hK.isClosed.measurableSet.inter isOpen_ball.measurableSet).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          (hK.isClosed.measurableSet.inter isOpen_ball.measurableSet).compl)
    have hUd : Pairwise (onFun Disjoint U) := disjoint_disjointed V
    have hUn : (⋃ j, U j) = K := iUnion_disjointed.trans hV
    have hUFin (j : Fin n) : ν (U j) ≠ ⊤ := ((measure_mono (hUK j)).trans_lt hKμ).ne
    let b (j : Fin n) := indicatorConstLp 2 (hU j) (hUFin j) (1 : ℂ)
    let J : (Fin n → ℂ) →ₗ[ℂ] Lp ℂ 2 ν := {
      toFun := fun a ↦ ∑ j, a j • b j
      map_add' := by intro a d; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intro z a; simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
    let J₀ : (Fin n → ℂ) →ₗ[ℝ] Lp ℂ 2 ν := J.restrictScalars ℝ
    let S : Submodule ℝ (Lp ℂ 2 ν) := LinearMap.range J₀
    let Y (i : ι) (ω : Ω) : Lp ℂ 2 ν := J (fun j ↦ f i ω (c j))
    refine ⟨S, Y, inferInstance, ?_, fun i ω ↦ ⟨fun j ↦ f i ω (c j), rfl⟩, ?_⟩
    · intro i
      change Measurable (fun ω : Ω ↦ ∑ j : Fin n, f i ω (c j) • b j)
      apply Finset.measurable_sum
      intro j _
      exact ((hf i).comp (measurable_id.prodMk measurable_const)).smul_const _
    · intro i
      have h := frequencyPartition_meanSquare (μ i) U c hU hUFin hUd (f i) (hf i) (X i) (hrepr i)
      change (∫⁻ ω, ENNReal.ofReal (‖X i ω - Y i ω‖ ^ 2) ∂μ i) = _ at h
      rw [h, hUn]
      have hCell (j : Fin n) :
          (∫⁻ p in U j, ∫⁻ ω, ENNReal.ofReal (‖f i ω p - f i ω (c j)‖ ^ 2) ∂μ i ∂ν) ≤
            e * ν (U j) := by
        rw [← Measure.restrict_apply_univ, ← lintegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hU j)] with p hp
        exact hOscK i p (c j) (hUK j hp) (hCK (hc j))
          (disjointed_subset V j hp).2
      refine (add_le_add (hTailK i) (Finset.sum_le_sum fun j _ ↦ hCell j)).trans ?_
      rw [← Finset.mul_sum, ← tsum_fintype, ← measure_iUnion hUd hU, hUn]
      have hPart : e * ν K ≤ δ / 2 := by
        calc
          _ ≤ e * (ν K + 1) := by gcongr; exact le_self_add
          _ = _ := ENNReal.div_mul_cancel hDenPos hDen
      exact (add_le_add_left hPart (δ / 2)).trans_eq (ENNReal.add_halves δ)
  let d (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hd (n : ℕ) : 0 < d n := ENNReal.inv_pos.mpr (by simp [d])
  have hdFin (n : ℕ) : d n < ⊤ := ENNReal.inv_lt_top.mpr (by simp [d])
  choose S Y hFinite hY hYS hClose using fun n ↦ hApprox (d n) (hd n)
  letI (n : ℕ) : FiniteDimensional ℝ (S n) := hFinite n
  have hXNorm (i : ι) : (∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ i) ≤ B := by
    have heq (ω : Ω) : ENNReal.ofReal (‖X i ω‖ ^ 2) =
        ∫⁻ p, ENNReal.ofReal (‖f i ω p‖ ^ 2) ∂ν := by
      rw [lp_two_lintegral]
      exact lintegral_congr_ae ((hrepr i ω).mono fun p h ↦ congrArg (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) h)
    simp_rw [heq]
    rw [lintegral_lintegral_swap ((hf i).norm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact hMom i
  apply isTightMeasureSet_of_finiteRank_meanSquare_approximation μ S X Y hX hY hYS
    (fun n ↦ 2 * B + 2 * d n) (fun n ↦ ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hB, ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hdFin n)⟩)
  · intro n i
    have h (ω : Ω) : ‖Y n i ω‖ ^ 2 ≤ 2 * ‖X i ω‖ ^ 2 + 2 * ‖X i ω - Y n i ω‖ ^ 2 := by
      have hTri := norm_sub_le (X i ω) (X i ω - Y n i ω)
      rw [sub_sub_cancel] at hTri
      have hs := pow_le_pow_left₀ (norm_nonneg _) hTri 2
      nlinarith [sq_nonneg (‖X i ω‖ - ‖X i ω - Y n i ω‖)]
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h ω)).trans ?_
    have hENN (x y : ℝ) : ENNReal.ofReal (2 * x ^ 2 + 2 * y ^ 2) =
        2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    simp_rw [hENN]
    rw [lintegral_add_left (((hX i).norm.pow_const 2).ennreal_ofReal.const_mul 2),
      lintegral_const_mul _ ((hX i).norm.pow_const 2).ennreal_ofReal,
      lintegral_const_mul _ (((hX i).sub (hY n i)).norm.pow_const 2).ennreal_ofReal]
    gcongr
    · exact hXNorm i
    · exact hClose n i
  · intro ε hε
    have hD : Tendsto d atTop (𝓝 0) := by
      exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (hD.eventually_lt_const hε).exists
    exact ⟨n, fun i ↦ (hClose n i).trans hn.le⟩

end CompactFrequency

section FrequencyDomination

variable [MetricSpace F] [BorelSpace F]

/-- An integrable common spectral envelope controls both the total
second moment and the tails along a compact frequency exhaustion. -/
theorem frequency_uniform_tail_of_domination (K : ℕ → Set F)
    (hK : ∀ n, IsCompact (K n)) (hKFin : ∀ n, ν (K n) < ⊤)
    (hKm : Monotone K) (hCover : (⋃ n, K n) = univ)
    (B : F → ℝ≥0∞) (hBInt : (∫⁻ p, B p ∂ν) < ⊤)
    (v : ι → F → ℝ≥0∞) (hDom : ∀ i p, v i p ≤ B p) :
    (∀ i, (∫⁻ p, v i p ∂ν) ≤ ∫⁻ p, B p ∂ν) ∧
      ∀ ε > 0, ∃ U : Set F, IsCompact U ∧ ν U < ⊤ ∧
        ∀ i, (∫⁻ p in Uᶜ, v i p ∂ν) ≤ ε := by
  let θ := ν.withDensity B
  have hθ : θ univ < ⊤ := by
    change (ν.withDensity B) univ < ⊤
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hInter : (⋂ n, (K n)ᶜ) = ∅ := by rw [← compl_iUnion, hCover, compl_univ]
  have hT : Tendsto (fun n ↦ θ ((K n)ᶜ)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := θ) (s := fun n ↦ (K n)ᶜ)
      (fun n ↦ (hK n).isClosed.measurableSet.compl.nullMeasurableSet)
      (fun _ _ h ↦ compl_subset_compl.mpr (hKm h))
      ⟨0, ((measure_mono (subset_univ _)).trans_lt hθ).ne⟩
    simpa only [hInter, measure_empty] using h
  refine ⟨fun i ↦ lintegral_mono (hDom i), fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := (hT.eventually_lt_const hε).exists
  refine ⟨K n, hK n, hKFin n, fun i ↦ (lintegral_mono (hDom i)).trans ?_⟩
  exact (le_of_eq (withDensity_apply _ (hK n).isClosed.measurableSet.compl).symm).trans hn.le

end FrequencyDomination

end PAM4D

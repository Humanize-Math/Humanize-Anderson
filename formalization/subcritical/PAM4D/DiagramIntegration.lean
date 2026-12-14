import PAM4D.WickComponents
import Mathlib.MeasureTheory.Integral.Pi

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

section Blocks

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
  {Z : V → Type*} [∀ v, MeasurableSpace (Z v)] (tag : V → B)

private abbrev Block (b : B) := {v : V // tag v = b}

private def assembleBlocks (z : ∀ (b : B) (v : Block tag b), Z v.1) (v : V) : Z v :=
  z (tag v) ⟨v, rfl⟩

private theorem assembleBlocks_measurePreserving (μ : ∀ v, Measure (Z v))
    [∀ v, SigmaFinite (μ v)] :
    MeasurePreserving (assembleBlocks (Z := Z) tag)
      (Measure.pi (fun b : B => Measure.pi (fun v : Block tag b => μ v.1))) (Measure.pi μ) := by
  have hm : Measurable (assembleBlocks (Z := Z) tag) := by
    apply measurable_pi_lambda
    intro v
    exact (measurable_pi_apply (⟨v, rfl⟩ : Block tag (tag v))).comp (measurable_pi_apply (tag v))
  refine ⟨hm, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  have hpre : assembleBlocks (Z := Z) tag ⁻¹' pi univ s =
      pi univ (fun b : B => pi univ (fun v : Block tag b => s v.1)) := by
    ext z
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hz b v
      rcases v with ⟨v, rfl⟩
      exact hz v
    · exact fun hz v => hz (tag v) ⟨v, rfl⟩
  rw [Measure.map_apply hm (MeasurableSet.pi countable_univ fun v _ => hs v), hpre,
    Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  calc
    _ = ∏ a : Sigma (Block tag), μ a.2.1 (s a.2.1) := (Fintype.prod_sigma _).symm
    _ = _ := (Equiv.sigmaFiberEquiv tag).prod_comp (fun v => μ v (s v))

private def assembleBlocksEquiv (μ : ∀ v, Measure (Z v)) [∀ v, SigmaFinite (μ v)] :
    (∀ (b : B) (v : Block tag b), Z v.1) ≃ᵐ (∀ v, Z v) where
  toEquiv := {
    toFun := assembleBlocks tag
    invFun := fun z b v => z v.1
    left_inv := fun z => funext fun b => funext fun ⟨v, h⟩ => by subst b; rfl
    right_inv := fun _ => rfl }
  measurable_toFun := (assembleBlocks_measurePreserving tag μ).measurable
  measurable_invFun := measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun v => measurable_pi_apply v.1

/-- Integrals of a product of functions on disjoint coordinate blocks
    factor with the actual product Haar measures. The grouping can be the
    quotient map of any set partition of the chain slots. -/
theorem diagram_integral_prod_blocks (μ : ∀ v, Measure (Z v)) [∀ v, SigmaFinite (μ v)]
    (F : (b : B) → (∀ v : Block tag b, Z v.1) → ℂ) :
    (∫ z, ∏ b : B, F b (fun v => z v.1) ∂Measure.pi μ) =
      ∏ b : B, ∫ z, F b z ∂Measure.pi (fun v : Block tag b => μ v.1) := by
  let ν (b : B) := Measure.pi (fun v : Block tag b => μ v.1)
  have hν (b : B) : SigmaFinite (ν b) := inferInstanceAs
    (SigmaFinite (Measure.pi (fun v : Block tag b => μ v.1)))
  letI (b : B) : MeasureSpace (∀ v : Block tag b, Z v.1) := ⟨ν b⟩
  letI (b : B) : SigmaFinite (volume : Measure (∀ v : Block tag b, Z v.1)) := hν b
  let f (z : ∀ v, Z v) := ∏ b : B, F b (fun v => z v.1)
  let e := assembleBlocksEquiv tag μ
  have he : MeasurePreserving e (Measure.pi ν) (Measure.pi μ) := assembleBlocks_measurePreserving tag μ
  calc
    _ = ∫ z, f (assembleBlocks tag z) ∂Measure.pi ν := (he.integral_comp' f).symm
    _ = ∫ z, ∏ b, F b (z b) ∂Measure.pi ν := by
      apply integral_congr_ae
      exact .of_forall fun z => Finset.prod_congr rfl fun b _ => congrArg (F b) <| funext fun v => by
        rcases v with ⟨v, rfl⟩
        rfl
    _ = _ := by
      have h := integral_fintype_prod_eq_prod B F
      rwa [volume_pi] at h

theorem diagram_integrable_prod_blocks (μ : ∀ v, Measure (Z v)) [∀ v, SigmaFinite (μ v)]
    (F : (b : B) → (∀ v : Block tag b, Z v.1) → ℂ)
    (hF : ∀ b, Integrable (F b) (Measure.pi (fun v : Block tag b => μ v.1))) :
    Integrable (fun z => ∏ b : B, F b (fun v => z v.1)) (Measure.pi μ) := by
  let ν (b : B) := Measure.pi (fun v : Block tag b => μ v.1)
  have hν (b : B) : SigmaFinite (ν b) := inferInstanceAs
    (SigmaFinite (Measure.pi (fun v : Block tag b => μ v.1)))
  letI (b : B) : MeasureSpace (∀ v : Block tag b, Z v.1) := ⟨ν b⟩
  letI (b : B) : SigmaFinite (volume : Measure (∀ v : Block tag b, Z v.1)) := hν b
  let F' (z : ∀ (b : B) (v : Block tag b), Z v.1) := ∏ b : B, F b (z b)
  have hInt : Integrable F' (Measure.pi ν) := by
    have h := Integrable.fintype_prod_dep (f := F) hF
    rwa [volume_pi] at h
  let e := assembleBlocksEquiv tag μ
  have hmp : MeasurePreserving e (Measure.pi ν) (Measure.pi μ) := assembleBlocks_measurePreserving tag μ
  apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
  refine hInt.congr (.of_forall fun z => Finset.prod_congr rfl fun b _ => congrArg (F b) ?_)
  funext v
  rcases v with ⟨v, rfl⟩
  rfl

end Blocks

section NoiseChains

open scoped Classical

variable {Ω Z V : Type*} {I : Type} [MeasurableSpace Ω] [MeasureSpace Z]
  [SigmaFinite (volume : Measure Z)] [Fintype V] [Fintype I] [LinearOrder I]
  {L B : ℝ} [Fact (0 < L)] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A chain with a deterministic integrable amplitude, evaluated against
    one spatial version of the mollified field. -/
def mollifiedNoiseChain (ξ : PAMTorus L → Ω → ℝ) (slot : I → V)
    (z : I → Z → PAMTorus L) (s : Finset I) (amp : V → Z → ℂ) (v : V) (ω : Ω) : ℂ :=
  ∫ u, amp v u * ((∏ i ∈ s.filter (fun i => slot i = v), ξ (z i u) ω : ℝ) : ℂ)

/-- The block moment of actual path integrals is a single deterministic
    Haar product integral over the Wick sum for that block. -/
theorem mollifiedNoiseChain_product_Wick
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    (slot : I → V) (z : I → Z → PAMTorus L) (hz : ∀ i, Measurable (z i)) (s : Finset I)
    (amp : V → Z → ℂ) (hAmp : ∀ v, Measurable (amp v)) (hAmpI : ∀ v, Integrable (amp v)) :
    Integrable (fun u : V → Z => (∏ v, amp v (u v)) * ((uvRealWickSum
      (fun i j => ∫ y, φ (z i (u (slot i)) - y) * φ (z j (u (slot j)) - y)) s : ℝ) : ℂ)) ∧
    (∫ ω, ∏ v, mollifiedNoiseChain ξ slot z s amp v ω ∂P) =
      ∫ u : V → Z, (∏ v, amp v (u v)) * ((uvRealWickSum
        (fun i j => ∫ y, φ (z i (u (slot i)) - y) * φ (z j (u (slot j)) - y)) s : ℝ) : ℂ) := by
  let A (u : V → Z) := ∏ v, amp v (u v)
  let p (i : I) (u : V → Z) := z i (u (slot i))
  have hA : Measurable A := Finset.measurable_prod _ fun v _ => (hAmp v).comp (measurable_pi_apply v)
  have hAI : Integrable A := Integrable.fintype_prod hAmpI
  have hp (i : I) : Measurable (p i) := (hz i).comp (measurable_pi_apply (slot i))
  obtain ⟨hI, hF⟩ := diagramMollified_path_Wick_fubini (I := I)
    (volume : Measure (V → Z)) W hφ hB ξ hξ hVersion p hp s A hA hAI
  refine ⟨hI.integral_prod_left.congr (.of_forall fun u => ?_), ?_⟩
  · have hargs : ∀ᵐ ω ∂P, ∀ i ∈ s, ξ (p i u) ω =
        W.evaluate (mollifierNoiseTest hφ hB (p i u)) ω :=
      (Finset.eventually_all s).2 (fun i _ => hVersion (p i u))
    have hprod := hargs.mono fun ω hω => Finset.prod_congr rfl hω
    change (∫ ω, A u * ((∏ i ∈ s, ξ (p i u) ω : ℝ) : ℂ) ∂P) = _
    rw [integral_const_mul, integral_complex_ofReal, integral_congr_ae hprod, mollifiedNoise_Wick]
  refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans hF
  let D (v : V) (u : Z) := amp v u * ((∏ i ∈ s.filter (fun i => slot i = v), ξ (z i u) ω : ℝ) : ℂ)
  calc
    _ = ∫ u : V → Z, ∏ v, D v (u v) := (integral_fintype_prod_eq_prod V D).symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun u => by
        have hprod := Finset.prod_fiberwise_eq_prod_filter s Finset.univ slot
          (fun i => ξ (z i (u (slot i))) ω)
        have hsame (v : V) :
            (∏ i ∈ s.filter (fun i => slot i = v), ξ (z i (u v)) ω) =
              ∏ i ∈ s.filter (fun i => slot i = v), ξ (z i (u (slot i))) ω := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        simp only [D, Finset.prod_mul_distrib, hsame, A, p, ← Complex.ofReal_prod]
        simp [hprod, Finset.filter_true_of_mem]

omit [Fintype I] in
private theorem chainWick_congr {f g : I → I → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, ∀ j ∈ s, f i j = g i j) : uvRealWickSum f s = uvRealWickSum g s := by
  by_cases hs : s.Nonempty
  · rw [uvRealWickSum, uvRealWickSum, dif_pos hs, dif_pos hs]
    dsimp only
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : s.min' hs ∈ s := Finset.min'_mem _ _
    have hj : j.1 ∈ s := Finset.mem_of_mem_erase j.2
    rw [h _ hi _ hj, chainWick_congr _ fun i hi' k hk' =>
      h i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi'))
        k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk'))]
  · rw [uvRealWickSum, uvRealWickSum, dif_neg hs, dif_neg hs]
termination_by s.card
decreasing_by exact (Finset.card_erase_lt_of_mem j.2).trans (Finset.card_erase_lt_of_mem hi)

noncomputable local instance : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance (p : Setoid V) : Fintype (Quotient p) := Fintype.ofFinite (Quotient p)

/-- The finite cumulant of actual integrated chains equals an integral of
    the connected Wick contributions, with all chains sharing the same noise. -/
theorem mollifiedNoiseChain_cumulant_connected
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    (root : V) (slot : I → V) (z : I → Z → PAMTorus L) (hz : ∀ i, Measurable (z i)) (s : Finset I)
    (amp : V → Z → ℂ) (hAmp : ∀ v, Measurable (amp v)) (hAmpI : ∀ v, Integrable (amp v)) :
    (∑ p : Setoid V, (diagramPartitionWeight p : ℂ) *
      ∏ b : Quotient p, ∫ ω, ∏ v : Block (Quotient.mk p) b,
        mollifiedNoiseChain ξ slot z s amp v.1 ω ∂P) =
    ∫ u : V → Z, (∏ v, amp v (u v)) * ((
      (diagramWickMatchingLists s).filter
        (fun pairs => ∀ v, UVReach (diagramWickProjectedEdges slot pairs) root v)).sum
          (diagramWickListWeight (fun i j => ∫ y,
            φ (z i (u (slot i)) - y) * φ (z j (u (slot j)) - y))) : ℝ) := by
  let A (u : V → Z) := ∏ v, amp v (u v)
  let cov (u : V → Z) (i j : I) := ∫ y, φ (z i (u (slot i)) - y) * φ (z j (u (slot j)) - y)
  let chain (v : V) (ω : Ω) := mollifiedNoiseChain ξ slot z s amp v ω
  let keep (p : Setoid V) (b : Quotient p) := s.filter (fun i => Quotient.mk p (slot i) = b)
  let project (p : Setoid V) (b : Quotient p) (i : I) : Block (Quotient.mk p) b :=
    if h : Quotient.mk p (slot i) = b then ⟨slot i, h⟩ else ⟨b.out, Quotient.out_eq b⟩
  let F (p : Setoid V) (b : Quotient p) (u : Block (Quotient.mk p) b → Z) :=
    (∏ v, amp v.1 (u v)) * ((uvRealWickSum (fun i j => ∫ y,
      φ (z i (u (project p b i)) - y) * φ (z j (u (project p b j)) - y)) (keep p b) : ℝ) : ℂ)
  have hBlock (p : Setoid V) (b : Quotient p) :
      Integrable (F p b) ∧ (∫ ω, ∏ v : Block (Quotient.mk p) b, chain v.1 ω ∂P) = ∫ u, F p b u := by
    obtain ⟨hI, hM⟩ := mollifiedNoiseChain_product_Wick W hφ hB ξ hξ hVersion
      (project p b) z hz (keep p b) (fun v => amp v.1) (fun v => hAmp v.1) (fun v => hAmpI v.1)
    refine ⟨hI, ?_⟩
    refine (integral_congr_ae (.of_forall fun ω => Finset.prod_congr rfl fun v _ => ?_)).trans hM
    have hfilter : (keep p b).filter (fun i => project p b i = v) = s.filter (fun i => slot i = v.1) := by
      ext i
      simp only [keep, Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hi, hq, hv⟩
        exact ⟨hi, by simpa [project, hq] using congrArg Subtype.val hv⟩
      · rintro ⟨hi, hv⟩
        have hq : Quotient.mk p (slot i) = b := (congrArg (Quotient.mk p) hv).trans v.2
        refine ⟨hi, hq, ?_⟩
        change (if h : Quotient.mk p (slot i) = b then (⟨slot i, h⟩ : Block (Quotient.mk p) b)
          else ⟨b.out, Quotient.out_eq b⟩) = v
        rw [dif_pos hq]
        exact Subtype.ext hv
    unfold chain mollifiedNoiseChain
    apply integral_congr_ae
    exact .of_forall fun u => congrArg (fun a : ℝ => amp v.1 u * (a : ℂ)) (by
      apply Finset.prod_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter]
      simpa only [Finset.mem_filter] using (Finset.ext_iff.mp hfilter i).symm)
  let G (p : Setoid V) (u : V → Z) := A u * ∏ b : Quotient p, (uvRealWickSum (cov u) (keep p b) : ℂ)
  have hFactor (p : Setoid V) (u : V → Z) :
      (∏ b : Quotient p, F p b (fun v => u v.1)) = G p u := by
    have hCov (b : Quotient p) : uvRealWickSum (fun i j => ∫ y,
          φ (z i (u (project p b i).1) - y) * φ (z j (u (project p b j).1) - y)) (keep p b) =
        uvRealWickSum (cov u) (keep p b) := by
      apply chainWick_congr
      intro i hi j hj
      have hi' := (Finset.mem_filter.mp (show i ∈ s.filter _ from hi)).2
      have hj' := (Finset.mem_filter.mp (show j ∈ s.filter _ from hj)).2
      simp [project, hi', hj', cov]
    have hA : (∏ b : Quotient p, ∏ v : Block (Quotient.mk p) b, amp v.1 (u v.1)) = A u :=
      (Fintype.prod_sigma (fun a : Sigma (Block (Quotient.mk p)) => amp a.2.1 (u a.2.1))).symm.trans
        ((Equiv.sigmaFiberEquiv (Quotient.mk p)).prod_comp (fun v => amp v (u v)))
    simp only [F, G, Finset.prod_mul_distrib, hCov, hA]
  have hInt (p : Setoid V) : Integrable (G p) := by
    simpa only [← volume_pi, hFactor] using diagram_integrable_prod_blocks (Quotient.mk p)
      (fun _ => (volume : Measure Z)) (F p) (fun b => by simpa only [volume_pi] using (hBlock p b).1)
  have hMom (p : Setoid V) : (∏ b : Quotient p,
      ∫ ω, ∏ v : Block (Quotient.mk p) b, chain v.1 ω ∂P) = ∫ u, G p u := by
    simp_rw [(hBlock p _).2]
    have h := diagram_integral_prod_blocks (Quotient.mk p) (fun _ => (volume : Measure Z)) (F p)
    simpa only [← volume_pi, hFactor] using h.symm
  change (∑ p : Setoid V, (diagramPartitionWeight p : ℂ) *
    ∏ b : Quotient p, ∫ ω, ∏ v : Block (Quotient.mk p) b, chain v.1 ω ∂P) = _
  simp_rw [hMom, ← integral_const_mul]
  rw [← integral_finset_sum _ (fun p _ => (hInt p).const_mul _)]
  apply integral_congr_ae
  exact .of_forall fun u => by
    have h := congrArg Complex.ofReal (diagramWick_cumulant_connected_only root slot (cov u) s)
    push_cast at h
    simp only [G, keep, mul_left_comm (↑(diagramPartitionWeight _) : ℂ) (A u), ← Finset.mul_sum]
    push_cast
    apply congrArg (fun a : ℂ => A u * a)
    convert h using 2
    ext pairs
    simp only [Finset.mem_filter]

end NoiseChains

/-- Bound the weighted norm of the signed sum of integrated diagram
    amplitudes by the sum of their absolute masses on the full product
    space. The weight can depend solely on the exterior coordinates. -/
theorem diagram_weighted_norm_sum_le {A Z I : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (s : Finset I) (w : A → ℝ≥0∞) (hw : Measurable w)
    (f : I → A × Z → ℂ) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ a, w a * ‖∑ i ∈ s, ∫ z, f i (a, z) ∂ν‖ₑ ∂μ) ≤
      ∑ i ∈ s, ∫⁻ q, w q.1 * ‖f i q‖ₑ ∂μ.prod ν := by
  let g (i : I) (q : A × Z) := w q.1 * ‖f i q‖ₑ
  have hg (i : I) (hi : i ∈ s) : Measurable (g i) := (hw.comp measurable_fst).mul (hf i hi).enorm
  have hrw (i : I) (hi : i ∈ s) :
      (∫⁻ a, ∫⁻ z, g i (a, z) ∂ν ∂μ) = ∫⁻ q, g i q ∂μ.prod ν :=
    (lintegral_prod _ (hg i hi).aemeasurable).symm
  calc
    _ ≤ ∫⁻ a, ∑ i ∈ s, ∫⁻ z, g i (a, z) ∂ν ∂μ := by
      apply lintegral_mono
      intro a
      change w a * ‖∑ i ∈ s, ∫ z, f i (a, z) ∂ν‖ₑ ≤ _
      have hsum : ‖∑ i ∈ s, ∫ z, f i (a, z) ∂ν‖ₑ ≤ ∑ i ∈ s, ‖∫ z, f i (a, z) ∂ν‖ₑ := by
        simp_rw [← ofReal_norm_eq_enorm]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      calc
        _ ≤ w a * ∑ i ∈ s, ∫⁻ z, ‖f i (a, z)‖ₑ ∂ν := mul_le_mul_left'
          (hsum.trans (Finset.sum_le_sum fun i _ => enorm_integral_le_lintegral_enorm _)) (w a)
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h : Measurable (fun z => ‖f i (a, z)‖ₑ) := (hf i hi).enorm.comp
            (measurable_const.prodMk measurable_id)
          exact (lintegral_const_mul (μ := ν) (w a) h).symm
    _ = ∑ i ∈ s, ∫⁻ a, ∫⁻ z, g i (a, z) ∂ν ∂μ :=
      lintegral_finset_sum _ (fun i hi => (hg i hi).lintegral_prod_right' (ν := ν))
    _ = _ := Finset.sum_congr rfl hrw

end PAM4D

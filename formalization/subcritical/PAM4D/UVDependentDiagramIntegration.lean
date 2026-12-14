import PAM4D.DiagramIntegration
import PAM4D.ChainDiagram

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

namespace PAM4D

section DependentNoiseChain

variable {Ω V : Type*} {I : Type} {Z : V → Type*} {L : ℝ}

/-- Read an insertion in a spatial coordinate space attached to its slot.
    The value on a mismatching slot is never used by a word or a pairing. -/
def uvDependentChainPoint (slot : I → V) (z : ∀ i, Z (slot i) → PAMTorus L)
    (v : V) (i : I) (y : Z v) : PAMTorus L :=
  if h : slot i = v then z i (cast (congrArg Z h.symm) y) else 0

@[simp] theorem uvDependentChainPoint_same (slot : I → V) (z : ∀ i, Z (slot i) → PAMTorus L)
    (i : I) (y : Z (slot i)) : uvDependentChainPoint slot z (slot i) i y = z i y := by
  simp [uvDependentChainPoint]

variable [∀ v, MeasureSpace (Z v)] [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem uvDependentChainPoint_measurable (slot : I → V) (z : ∀ i, Z (slot i) → PAMTorus L)
    (hz : ∀ i, Measurable (z i)) (v : V) (i : I) : Measurable (uvDependentChainPoint slot z v i) := by
  by_cases h : slot i = v
  · subst v
    have hF : uvDependentChainPoint slot z (slot i) i = z i := funext (uvDependentChainPoint_same slot z i)
    rw [hF]
    exact hz i
  · have hF : uvDependentChainPoint slot z v i = fun _ => 0 := by
      funext y
      exact dif_neg h
    rw [hF]
    exact measurable_const

variable [MeasurableSpace Ω] [Fintype V]

/-- A word integral over its own insertion coordinates. Different slots
    can have different lengths and carrier measures. -/
def uvDependentMollifiedChain (ξ : PAMTorus L → Ω → ℝ) (slot : I → V)
    (z : ∀ i, Z (slot i) → PAMTorus L) (s : Finset I) (amp : ∀ v, Z v → ℂ) (v : V) (ω : Ω) : ℂ :=
  ∫ a, amp v a * ((∏ i ∈ s.filter (fun i => slot i = v), ξ (uvDependentChainPoint slot z v i a) ω : ℝ) : ℂ)

variable [Fintype I] [LinearOrder I] [∀ v, SigmaFinite (volume : Measure (Z v))]
  {B : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Wick's moment formula for independently integrated slots of arbitrary,
    possibly unequal chain lengths and a common mollified field. -/
theorem uvDependentMollifiedChain_product_Wick
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    (slot : I → V) (z : ∀ i, Z (slot i) → PAMTorus L) (hz : ∀ i, Measurable (z i)) (s : Finset I)
    (amp : ∀ v, Z v → ℂ) (hAmp : ∀ v, Measurable (amp v)) (hAmpI : ∀ v, Integrable (amp v)) :
    let F (u : ∀ v, Z v) := (∏ v, amp v (u v)) * ((uvRealWickSum
      (fun i j => ∫ y, φ (z i (u (slot i)) - y) * φ (z j (u (slot j)) - y)) s : ℝ) : ℂ)
    Integrable (fun ω => ∏ v, uvDependentMollifiedChain ξ slot z s amp v ω) P ∧ Integrable F ∧
      (∫ ω, ∏ v, uvDependentMollifiedChain ξ slot z s amp v ω ∂P) = ∫ u, F u := by
  let A (u : ∀ v, Z v) := ∏ v, amp v (u v)
  let p (i : I) (u : ∀ v, Z v) := z i (u (slot i))
  have hA : Measurable A := Finset.measurable_prod _ fun v _ => (hAmp v).comp (measurable_pi_apply v)
  have hAI : Integrable A := Integrable.fintype_prod_dep hAmpI
  have hp (i : I) : Measurable (p i) := (hz i).comp (measurable_pi_apply (slot i))
  obtain ⟨hI, hF⟩ := diagramMollified_path_Wick_fubini (I := I) (volume : Measure (∀ v, Z v))
    W hφ hB ξ hξ hVersion p hp s A hA hAI
  have hEq (ω : Ω) : (∏ v, uvDependentMollifiedChain ξ slot z s amp v ω) =
      ∫ u : ∀ v, Z v, A u * ((∏ i ∈ s, ξ (p i u) ω : ℝ) : ℂ) := by
    let D (v : V) (u : Z v) := amp v u * ((∏ i ∈ s.filter (fun i => slot i = v),
      ξ (uvDependentChainPoint slot z v i u) ω : ℝ) : ℂ)
    calc
      _ = ∫ u : ∀ v, Z v, ∏ v, D v (u v) := (integral_fintype_prod_eq_prod V D).symm
      _ = _ := by
        apply integral_congr_ae
        exact .of_forall fun u => by
          have hprod := Finset.prod_fiberwise_eq_prod_filter s Finset.univ slot (fun i => ξ (p i u) ω)
          have hsame (v : V) : (∏ i ∈ s.filter (fun i => slot i = v),
              ξ (uvDependentChainPoint slot z v i (u v)) ω) =
                ∏ i ∈ s.filter (fun i => slot i = v), ξ (p i u) ω := by
            apply prod_congr rfl
            intro i hi
            have hv := (mem_filter.mp hi).2
            subst v
            exact congrArg (fun y => ξ y ω) (uvDependentChainPoint_same slot z i (u (slot i)))
          simp only [D, Finset.prod_mul_distrib, hsame, A, ← Complex.ofReal_prod]
          simp [hprod, Finset.filter_true_of_mem]
  refine ⟨hI.integral_prod_right.congr (.of_forall fun ω => (hEq ω).symm), ?_, ?_⟩
  · refine hI.integral_prod_left.congr (.of_forall fun u => ?_)
    have hargs : ∀ᵐ ω ∂P, ∀ i ∈ s, ξ (p i u) ω = W.evaluate (mollifierNoiseTest hφ hB (p i u)) ω :=
      (Finset.eventually_all s).2 (fun i _ => hVersion (p i u))
    have hProd := hargs.mono fun ω hω => Finset.prod_congr rfl hω
    change (∫ ω, A u * ((∏ i ∈ s, ξ (p i u) ω : ℝ) : ℂ) ∂P) = _
    rw [integral_const_mul, integral_complex_ofReal, integral_congr_ae hProd, mollifiedNoise_Wick]
  · exact (integral_congr_ae (.of_forall hEq)).trans hF

omit [Fintype I] in
private theorem uvWickSum_congr_on {c d : I → I → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, ∀ j ∈ s, c i j = d i j) : uvRealWickSum c s = uvRealWickSum d s := by
  rw [diagramWickMatchingLists_sum c, diagramWickMatchingLists_sum d]
  apply sum_congr rfl
  intro p hp
  unfold diagramWickListWeight
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  obtain ⟨h₁, h₂⟩ := (diagramWickMatchingLists_nodup_endpoints hp).2 e he
  exact h _ h₁ _ h₂

abbrev UVDependentBlock (p : Setoid V) (b : Quotient p) := {v : V // Quotient.mk p v = b}

noncomputable local instance uvDependentPartitionFintype : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance uvDependentBlockFintype (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- The actual cumulant of dependent spatial word integrals is the sum of
    Wick pairings connecting the chain slots. Each block moment is integrable. -/
theorem uvDependentMollifiedChain_cumulant_connected
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    (root : V) (slot : I → V) (z : ∀ i, Z (slot i) → PAMTorus L) (hz : ∀ i, Measurable (z i)) (s : Finset I)
    (amp : ∀ v, Z v → ℂ) (hAmp : ∀ v, Measurable (amp v)) (hAmpI : ∀ v, Integrable (amp v)) :
    let chain := uvDependentMollifiedChain ξ slot z s amp
    (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, chain v.1 ω) P) ∧
    (∑ p : Setoid V, (diagramPartitionWeight p : ℂ) *
      ∏ b : Quotient p, ∫ ω, ∏ v : UVDependentBlock p b, chain v.1 ω ∂P) =
    ∫ u : ∀ v, Z v, (∏ v, amp v (u v)) * ((
      (diagramWickMatchingLists s).filter
        (fun pairs => ∀ v, UVReach (diagramWickProjectedEdges slot pairs) root v)).sum
          (diagramWickListWeight (fun i j => ∫ y,
            φ (z i (u (slot i)) - y) * φ (z j (u (slot j)) - y))) : ℝ) := by
  let A (u : ∀ v, Z v) := ∏ v, amp v (u v)
  let cov (u : ∀ v, Z v) (i j : I) := ∫ y, φ (z i (u (slot i)) - y) * φ (z j (u (slot j)) - y)
  let chain := uvDependentMollifiedChain ξ slot z s amp
  let keep (p : Setoid V) (b : Quotient p) := s.filter (fun i => Quotient.mk p (slot i) = b)
  let project (p : Setoid V) (b : Quotient p) (i : I) : UVDependentBlock p b :=
    if h : Quotient.mk p (slot i) = b then ⟨slot i, h⟩ else ⟨b.out, Quotient.out_eq b⟩
  let zB (p : Setoid V) (b : Quotient p) (i : I) (y : Z (project p b i).1) :=
    uvDependentChainPoint slot z (project p b i).1 i y
  let F (p : Setoid V) (b : Quotient p) (u : ∀ v : UVDependentBlock p b, Z v.1) :=
    (∏ v, amp v.1 (u v)) * ((uvRealWickSum (fun i j => ∫ y,
      φ (zB p b i (u (project p b i)) - y) * φ (zB p b j (u (project p b j)) - y)) (keep p b) : ℝ) : ℂ)
  have hBlock (p : Setoid V) (b : Quotient p) :
      Integrable (fun ω => ∏ v : UVDependentBlock p b, chain v.1 ω) P ∧ Integrable (F p b) ∧
      (∫ ω, ∏ v : UVDependentBlock p b, chain v.1 ω ∂P) = ∫ u, F p b u := by
    obtain ⟨hProd, hI, hM⟩ := uvDependentMollifiedChain_product_Wick W hφ hB ξ hξ hVersion
      (project p b) (zB p b) (fun i => uvDependentChainPoint_measurable slot z hz (project p b i).1 i)
      (keep p b) (fun v => amp v.1) (fun v => hAmp v.1) (fun v => hAmpI v.1)
    have hFilter (v : UVDependentBlock p b) :
        (keep p b).filter (fun i => project p b i = v) = s.filter (fun i => slot i = v.1) := by
      ext i
      simp only [keep, Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hi, hq, hv⟩
        exact ⟨hi, by simpa [project, hq] using congrArg Subtype.val hv⟩
      · rintro ⟨hi, hv⟩
        have hq : Quotient.mk p (slot i) = b := (congrArg (Quotient.mk p) hv).trans v.2
        refine ⟨hi, hq, ?_⟩
        exact (dif_pos hq).trans (Subtype.ext hv)
    have hData (v : UVDependentBlock p b) (i : I) (hv : project p b i = v) (y : Z v.1) :
        uvDependentChainPoint (Z := fun a : UVDependentBlock p b => Z a.1) (project p b) (zB p b) v i y =
          uvDependentChainPoint slot z v.1 i y := by
      subst v
      simp only [uvDependentChainPoint_same, zB]
    have hEq (ω : Ω) :
        (∏ v : UVDependentBlock p b, chain v.1 ω) =
          ∏ v : UVDependentBlock p b, uvDependentMollifiedChain ξ (project p b) (zB p b) (keep p b) (fun a => amp a.1) v ω := by
      apply prod_congr rfl
      intro v _
      unfold chain uvDependentMollifiedChain
      apply integral_congr_ae
      exact .of_forall fun y => congrArg (fun r : ℝ => amp v.1 y * (r : ℂ)) (by
        refine prod_congr ?_ ?_
        · convert (hFilter v).symm using 1
          ext j
          simp only [mem_filter]
        · intro i hi
          simp only [mem_filter] at hi
          exact (congrArg (fun a => ξ a ω) (hData v i hi.2 y)).symm)
    exact ⟨hProd.congr (.of_forall fun ω => (hEq ω).symm), hI, (integral_congr_ae (.of_forall hEq)).trans hM⟩
  refine ⟨fun p b => (hBlock p b).1, ?_⟩
  let G (p : Setoid V) (u : ∀ v, Z v) := A u * ∏ b : Quotient p, (uvRealWickSum (cov u) (keep p b) : ℂ)
  have hFactor (p : Setoid V) (u : ∀ v, Z v) :
      (∏ b : Quotient p, F p b (fun v => u v.1)) = G p u := by
    have hCov (b : Quotient p) : uvRealWickSum (fun i j => ∫ y,
          φ (zB p b i (u (project p b i).1) - y) * φ (zB p b j (u (project p b j).1) - y)) (keep p b) =
        uvRealWickSum (cov u) (keep p b) := by
      apply uvWickSum_congr_on
      intro i hi j hj
      have hi' := (Finset.mem_filter.mp (show i ∈ s.filter _ from hi)).2
      have hj' := (Finset.mem_filter.mp (show j ∈ s.filter _ from hj)).2
      have hEval (i : I) (he : Quotient.mk p (slot i) = b) :
          zB p b i (u (project p b i).1) = z i (u (slot i)) := by
        have hProj : project p b i = (⟨slot i, he⟩ : UVDependentBlock p b) := dif_pos he
        exact (congrArg (fun v : UVDependentBlock p b => uvDependentChainPoint slot z v.1 i (u v.1))
          hProj).trans (uvDependentChainPoint_same slot z i (u (slot i)))
      rw [hEval i hi', hEval j hj']
    have hA : (∏ b : Quotient p, ∏ v : UVDependentBlock p b, amp v.1 (u v.1)) = A u :=
      (Fintype.prod_sigma (fun a : Sigma (UVDependentBlock p) => amp a.2.1 (u a.2.1))).symm.trans
        ((Equiv.sigmaFiberEquiv (Quotient.mk p)).prod_comp (fun v => amp v (u v)))
    simp only [F, G, Finset.prod_mul_distrib, hCov, hA]
  have hInt (p : Setoid V) : Integrable (G p) := by
    simpa only [← volume_pi, hFactor] using diagram_integrable_prod_blocks (Quotient.mk p)
      (fun v => (volume : Measure (Z v))) (F p) (fun b => by simpa only [volume_pi] using (hBlock p b).2.1)
  have hMom (p : Setoid V) : (∏ b : Quotient p,
      ∫ ω, ∏ v : UVDependentBlock p b, chain v.1 ω ∂P) = ∫ u, G p u := by
    simp_rw [(hBlock p _).2.2]
    have h := diagram_integral_prod_blocks (Quotient.mk p) (fun v => (volume : Measure (Z v))) (F p)
    simpa only [← volume_pi, hFactor] using h.symm
  change (∑ p : Setoid V, (diagramPartitionWeight p : ℂ) *
    ∏ b : Quotient p, ∫ ω, ∏ v : UVDependentBlock p b, chain v.1 ω ∂P) = _
  simp_rw [hMom, ← integral_const_mul]
  rw [← integral_finset_sum _ (fun p _ => (hInt p).const_mul _) ]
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

/-- The finite-arithmetic partition formula with actual Bochner moments. -/
def uvOrderedCumulant (P : Measure Ω) (X : V → Ω → ℂ) : ℂ :=
  ∑ p : Setoid V, (diagramPartitionWeight p : ℂ) *
    ∏ b : Quotient p, ∫ ω, ∏ v : UVDependentBlock p b, X v.1 ω ∂P

omit [IsProbabilityMeasure P] in
theorem uvOrderedCumulant_mul_slots (c : V → ℂ) (X : V → Ω → ℂ) :
    uvOrderedCumulant P (fun v ω => c v * X v ω) = (∏ v, c v) * uvOrderedCumulant P X := by
  have hCoeff (p : Setoid V) : (∏ b : Quotient p, ∏ v : UVDependentBlock p b, c v.1) = ∏ v, c v :=
    (Fintype.prod_sigma (fun j : Sigma (UVDependentBlock p) => c j.2.1)).symm.trans
      ((Equiv.sigmaFiberEquiv (Quotient.mk p)).prod_comp c)
  unfold uvOrderedCumulant
  simp_rw [Finset.prod_mul_distrib, integral_const_mul, Finset.prod_mul_distrib, hCoeff, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  ring

omit [IsProbabilityMeasure P] in
/-- Expand simultaneous choices in all slots. Only block products required
    by the cumulant are needed in the integrability hypothesis. -/
theorem uvOrderedCumulant_sum_choices {J : V → Type*} [∀ v, Fintype (J v)] [∀ v, Inhabited (J v)]
    (X : ∀ v, J v → Ω → ℂ)
    (hI : ∀ a : ∀ v, J v, ∀ (p : Setoid V) (b : Quotient p),
      Integrable (fun ω => ∏ v : UVDependentBlock p b, X v.1 (a v.1) ω) P) :
    uvOrderedCumulant P (fun v ω => ∑ j : J v, X v j ω) =
      ∑ a : ∀ v, J v, uvOrderedCumulant P (fun v => X v (a v)) := by
  have hBlock (p : Setoid V) (b : Quotient p) :
      (∫ ω, ∏ v : UVDependentBlock p b, ∑ j : J v.1, X v.1 j ω ∂P) =
        ∑ a : ∀ v : UVDependentBlock p b, J v.1, ∫ ω, ∏ v : UVDependentBlock p b, X v.1 (a v) ω ∂P := by
    have hLocal (a : ∀ v : UVDependentBlock p b, J v.1) :
        Integrable (fun ω => ∏ v : UVDependentBlock p b, X v.1 (a v) ω) P := by
      let a' (v : V) : J v := if h : Quotient.mk p v = b then a ⟨v,h⟩ else default
      have hEq : (fun ω => ∏ v : UVDependentBlock p b, X v.1 (a' v.1) ω) =
          fun ω => ∏ v : UVDependentBlock p b, X v.1 (a v) ω := by
        funext ω
        apply prod_congr rfl
        intro v _
        have he : a' v.1 = a v := dif_pos v.2
        rw [he]
      exact hEq ▸ hI a' p b
    simp_rw [Fintype.prod_sum]
    exact integral_finset_sum _ (fun a _ => hLocal a)
  have hBlocks (p : Setoid V) :
      (∏ b : Quotient p, ∑ a : ∀ v : UVDependentBlock p b, J v.1,
        ∫ ω, ∏ v : UVDependentBlock p b, X v.1 (a v) ω ∂P) =
      ∑ a : ∀ v, J v, ∏ b : Quotient p, ∫ ω, ∏ v : UVDependentBlock p b, X v.1 (a v.1) ω ∂P := by
    rw [Fintype.prod_sum]
    let e : (∀ (b : Quotient p) (v : UVDependentBlock p b), J v.1) ≃ (∀ v, J v) :=
      { toFun := fun a v => a (Quotient.mk p v) ⟨v,rfl⟩
        invFun := fun a _ v => a v.1
        left_inv := fun a => funext fun b => funext fun ⟨v, h⟩ => by subst b; rfl
        right_inv := fun _ => rfl }
    rw [← e.sum_comp (fun a => ∏ b : Quotient p, ∫ ω, ∏ v : UVDependentBlock p b, X v.1 (a v.1) ω ∂P)]
    apply sum_congr rfl
    intro a _
    apply prod_congr rfl
    intro b _
    apply integral_congr_ae
    exact .of_forall fun ω => prod_congr rfl fun v _ => by
      rcases v with ⟨v, rfl⟩
      rfl
  unfold uvOrderedCumulant
  simp_rw [hBlock, hBlocks, Finset.mul_sum]
  exact Finset.sum_comm

end DependentNoiseChain

end PAM4D

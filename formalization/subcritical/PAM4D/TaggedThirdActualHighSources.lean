import PAM4D.TaggedThirdHighSources
import PAM4D.WilsonLogArityCap

/-! The upward and singleton contributions for the physical real clock. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
local instance taggedThirdActualFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

set_option maxHeartbeats 1500000 in
theorem taggedThird_highSourceNorm_actual_le [IsProbabilityMeasure P] (p : ℕ) {ρ γ δ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (m : Fin 3 → ℂ) (hm : ∀ i, 1 ≤ (m i).re) {G Q : Fin 3 → ℂ[X]}
      (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonShortEnd ε ρ),
      let r := wilsonLogRadius ε t
      let hτ := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
      let X (i : Fin 3) (j : ℕ) (a b : PAMTorus L) (ω : Ω) :=
        wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) M j hτ (r^2) (A ω) a b
      let H i := taggedMixed22Head4 δ r (m i)
      let Y := wilsonLogArityCap (P := P) p (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ)))) ≤
        ENNReal.ofReal C * (Y 4 t + 2 * (Y 1 t * Y 3 t)) := by
  obtain ⟨C,hC,hSrc⟩ := wilsonEndpointSource_actual_norm_bounds (P := P) p hρ hρ₁ hγ hδ zero_lt_one le_rfl hSmall
  refine ⟨3*C,by positivity,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA m hm G Q hG hQ M ε t hε ht r hτ X H Y
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hlt : r < ρ := by
    have h := Real.exp_lt_exp.mpr ht
    rw [wilsonShortEnd, Real.exp_log (div_pos hρ hε)] at h
    simpa only [r,wilsonLogRadius,mul_comm] using (lt_div_iff₀ hε).mp h
  have hHV (i : Fin 3) : compactTorusAngledWilsonConnector L ρ γ δ (r^2) 1 (m i) = H i :=
    funext fun d => by
      simpa only [Real.sqrt_sq hr.le,H] using compactTorusAngledWilsonConnector_real_short (γ := γ) (δ := δ)
        (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hlt.le 2) (m i) d
  have hrEq : wilsonRadius ρ γ (r^2) = r := by
    rw [wilsonRadius, if_pos (pow_le_pow_left₀ hr.le hlt.le 2), Real.sqrt_sq hr.le]
  have hH (i : Fin 3) : Measurable (H i) := taggedMixed22Head4_measurable δ r (m i)
  have hRegular {I E : Type} [Fintype I] (root : I) (d : I → Fin 3) (e : I × Bool → E) (n : I → ℕ) :=
    wilsonEndpointFamily_actual_regular (P := P) (L := L) root d e hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      (u := 1) (by simp) (by simp) m hτ (r^2) hG hQ (fun _ => M) n
  have hReg {I : Type} [Fintype I] (root : I) (d : I → Fin 3) (n : I → ℕ) :
      Measurable (wilsonSlotEndpointFamily (P := P) X d n) ∧
      ∀ a z, wilsonSlotEndpointFamily (P := P) X d n (fun j => a+z j) = wilsonSlotEndpointFamily (P := P) X d n z := by
    have h := hRegular root d (id : I×Bool → I×Bool) n
    exact ⟨h.1,h.2.2⟩
  have hCap {I : Type} [Fintype I] (root : I) (d : I → Fin 3) :
      (∑ n ∈ wilsonRetainedSlotDegrees I M,
        wilsonSlotEndpointNorm (P := P) r p X d (fun v => (n v:ℕ))) ≤ Y (Fintype.card I) t := by
    have hTime : wilsonHeatTime ε ρ γ t = r^2 := by
      rw [wilsonHeatTime, if_pos ht.le]
      simp only [r,wilsonLogRadius,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat]
    have hX : wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M
        (ρ := ρ) (γ := γ) hε hδ A t = X := by
      unfold wilsonLogSampleVertex
      rw [hTime]
    unfold Y wilsonLogArityCap
    rw [hX]
    exact wilsonFiniteArityNorm_bound (P := P) root r p M X d
      (fun ℓ n => hReg (Fintype.equivFin I root) ℓ n)
  have hNorm (n : Fin 3 → ℕ) (i : Fin 3) (j : WilsonDegreeSplit n i) :=
    hSrc hL W hφ hcφ hφM hB ξ hξ hVersion A hA (u := 1) (by simp) (by simp) m (by simpa using hm)
      (sq_pos_of_pos hr) hG hQ (fun _ => M) n i j.1.1 j.1.2
  have hUM (n : Fin 3 → ℕ) (i : Fin 3) (j : WilsonDegreeSplit n i) :
      Measurable (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) := by
    let d (v : Option (Option (WilsonOtherSlot i))) := v.elim i (fun q => q.elim i Subtype.val)
    let ns (v : Option (Option (WilsonOtherSlot i))) := v.elim j.1.1 (fun q => q.elim j.1.2 (fun k => n k.1))
    have h := (hRegular none d (wilsonUpwardEndpointIndex i) ns).1
    have he : wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2 =
        (fun z => wilsonEndpointFamily (P := P) (fun v => X (d v) (ns v)) (z ∘ wilsonUpwardEndpointIndex i)) := by
      funext z
      unfold wilsonUpwardEndpointFamily
      congr 1
      funext v
      rcases v with (_ | _ | v) <;> rfl
    rw [he]
    exact h
  have hBM (n : Fin 3 → ℕ) (i : Fin 3) (a : ℕ) (J : Finset (Fin 3)) :
      Measurable (wilsonLeftEndpointFamily (P := P) X i n a J) ∧
      Measurable (wilsonRightEndpointFamily (P := P) X i n a J) := by
    let d (v : Option (WilsonBlockSlot J)) := v.elim i Subtype.val
    let ns (v : Option (WilsonBlockSlot J)) := v.elim a (fun k => n k.1)
    have hL₁ := (hRegular none d (wilsonLeftEndpointIndex J) ns).1
    have hR₁ := (hRegular none d (wilsonRightEndpointIndex J) ns).1
    constructor
    · have he : wilsonLeftEndpointFamily (P := P) X i n a J =
          (fun z => wilsonEndpointFamily (P := P) (fun v => X (d v) (ns v)) (z ∘ wilsonLeftEndpointIndex J)) := by
        funext z
        unfold wilsonLeftEndpointFamily
        congr 1
        funext v
        cases v <;> rfl
      rw [he]
      exact hL₁
    · have he : wilsonRightEndpointFamily (P := P) X i n a J =
          (fun z => wilsonEndpointFamily (P := P) (fun v => X (d v) (ns v)) (z ∘ wilsonRightEndpointIndex J)) := by
        funext z
        unfold wilsonRightEndpointFamily
        congr 1
        funext v
        cases v <;> rfl
      rw [he]
      exact hR₁
  have h := taggedThird_highSourceNorm_le (P := P) r p M X H (fun k => Y k t) (ENNReal.ofReal C) hReg hCap
    (fun n i j => ⟨endpointUpwardSource_measurable _ _ (hUM n i j) (hH i), by
      simpa only [wilsonCompleteUpwardTerm,hrEq,hHV,Fintype.card_fin,Nat.reduceAdd] using (hNorm n i j).1⟩)
    (fun n i j J => ⟨(endpointBinarySource_measurable _ _ _ (hBM n i j.1.1 J.1).1
      (hBM n i j.1.2 (hierarchyRemaining i \ J.1)).2 (hH i)).comp
        (measurable_pi_lambda _ fun s => measurable_pi_apply (wilsonBinaryExteriorIndex i J.1 (mem_powerset.mp J.2) s)), by
      simpa only [wilsonCompleteBinaryTerm,hrEq,hHV,Fintype.card_fin,mul_assoc] using (hNorm n i j).2 J.1 (mem_powerset.mp J.2)⟩)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), show ENNReal.ofReal (3:ℝ) = 3 by norm_num]
  simpa only [mul_left_comm (ENNReal.ofReal C) (3:ℝ≥0∞), mul_assoc] using h

theorem taggedThird_highSourceNorm_coupling_bound {Y : ℕ → ℝ≥0∞} {F : ℝ≥0∞}
    {C A₁ A₃ A₄ h : ℝ} (hC : 0 ≤ C) (h₁ : 0 ≤ A₁) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) (hh : 0 ≤ h)
    (hY₁ : Y 1 ≤ ENNReal.ofReal (A₁*h)) (hY₃ : Y 3 ≤ ENNReal.ofReal (A₃*h^2))
    (hY₄ : Y 4 ≤ ENNReal.ofReal (A₄*h^3)) (hF : F ≤ ENNReal.ofReal C*(Y 4+2*(Y 1*Y 3))) :
    F ≤ ENNReal.ofReal (C*(A₄+2*A₁*A₃)*h^3) := by
  refine hF.trans ((mul_le_mul_left' (add_le_add hY₄ (mul_le_mul_left' (mul_le_mul' hY₁ hY₃) 2)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg h₁ hh), ← show ENNReal.ofReal (2:ℝ) = 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC]
  congr 1
  ring

end PAM4D

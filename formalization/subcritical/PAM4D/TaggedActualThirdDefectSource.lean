import PAM4D.TaggedActualThirdPrincipalDuhamel
import PAM4D.TaggedActualHierarchyRegularity

/-! Identification of the actual relative third-defect forcing after principal subtraction. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)
local instance taggedThirdDefectSourceFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

def taggedThirdPhysicalDefectCorrection4 (X : ℝ → Fin 3 → ℕ → T → T → Ω → ℂ)
    (m : Fin 3 → ℂ) (G Q : Fin 3 → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (n : Fin 3 → Fin (M+1)) (v : ℝ) (z : Z) : ℂ :=
  ∑ j : TaggedThirdPhysicalPlacement4 (fun w => (n w:ℕ)),
    let b := taggedThirdDaughterMovingMass4 (P := P) X M n j v
    let d := taggedThirdDaughterMovingTangent4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A n j v
    let s := taggedHeatClock ε v
    (((Complex.exp (-(m j.1)*(s:ℝ))-1)*(b.1*b.2)) *
      compactRelativeMeasureSmoothing4 L (δ*s) (taggedFreeThirdRawDerivative4 s j.1 j.2.1) (fun _ => 1) z) -
        (d.1*b.2+b.1*d.2) * compactRelativeMeasureSmoothing4 L (δ*s) (taggedFreeThirdRaw4 s j.1 j.2.1) (fun _ => 1) z

set_option maxHeartbeats 2500000 in
/-- The actual signed log derivative of the third defect contains
only the already-bounded physical source and the two genuine raw
placement correction terms. -/
theorem taggedThirdPhysicalDefectSource4_eq_short (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (m : Fin 3 → ℂ) {G Q : Fin 3 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (n : Fin 3 → Fin (M+1)) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hδh : δ < 1 / 2) (ht : t < wilsonShortEnd ε ρ) (z : Z) :
    let X (v : ℝ) := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A v
    let r := wilsonLogRadius ε t
    let D := wilsonLogEndpointSource (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) (fun v => (n v:ℕ))
      (ρ := ρ) (γ := γ) hε hδ A t
    let H i := taggedMixed22Head4 δ r (m i)
    wilsonEndpointRelativeProfile taggedThirdCompleteEndpointOrder4 D z -
      taggedThirdPrincipalPhysicalTangent4 (P := P) X m G Q M (ρ := ρ) (γ := γ) hε hδ A n t z =
      wilsonEndpointRelativeProfile taggedThirdCompleteEndpointOrder4
        (taggedThirdSignedEndpointSource4 (P := P) (X t) M δ r H n) z +
      taggedThirdPhysicalDefectCorrection4 (P := P) X m G Q M (ρ := ρ) (γ := γ) hε hδ A n t z := by
  intro X r D H
  let s := taggedHeatClock ε t
  let x := Fin.cons (α := fun _ => T) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm
  let dn (i : Fin 3) := (n i:ℕ)
  let hτ : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hs : s = r^2 := by unfold s r taggedHeatClock wilsonLogRadius; rw [mul_pow,← Real.exp_nat_mul]; rfl
  have hD : D = wilsonCompleteConnectorSum (P := P) (X t) H dn :=
    taggedActualWilsonShortSource4_eq_complete hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hG hQ M
      dn (fun i => Nat.le_of_lt_succ (n i).isLt) hε hρ hγ hδ hδh ht
  have hReg (i : Fin 3) (a b : ℕ) (J : Finset (Fin 3)) :=
    taggedActualWilsonDaughters4_regular hL W hφ hcφ hφM hB ξ hξ hVersion A hA (u := 1) (by simp) (by simp) m hG hQ
      (fun _ => M) dn hτ (wilsonHeatTime ε ρ γ t) i a b J
  have hFl (i : Fin 3) (f : Bool) (j : WilsonDegreeSplit dn i) :
      let J := taggedThirdBinarySplit4 i f
      let F := taggedWilsonLeftDegreeProfile4 (P := P) (X t) i J.1 (taggedBinaryDegreePair M i J.1 ⟨n,j⟩).1
      Continuous F ∧ ∀ a z, F (fun v => a+z v) = F z := by
    intro J F
    unfold F
    rw [taggedWilsonLeftDegreeProfile4_binary (X t) M i J ⟨n,j⟩]
    exact (hReg i j.1.1 j.1.2 J.1).2.1
  have hFr (i : Fin 3) (f : Bool) (j : WilsonDegreeSplit dn i) :
      let J := taggedThirdBinarySplit4 i f
      let F := taggedWilsonRightDegreeProfile4 (P := P) (X t) i (hierarchyRemaining i \ J.1)
        (taggedBinaryDegreePair M i J.1 ⟨n,j⟩).2
      Continuous F ∧ ∀ a z, F (fun v => a+z v) = F z := by
    intro J F
    unfold F
    rw [taggedWilsonRightDegreeProfile4_binary (X t) M i J ⟨n,j⟩]
    exact (hReg i j.1.1 j.1.2 (hierarchyRemaining i \ J.1)).2.2
  let ν (j : TaggedThirdPhysicalPlacement4 dn) :=
    compactRelativeMeasureSmoothing4 L (δ*s) (taggedFreeThirdRawDerivative4 s j.1 j.2.1) (fun _ => 1) z
  let μ (j : TaggedThirdPhysicalPlacement4 dn) :=
    compactRelativeMeasureSmoothing4 L (δ*s) (taggedFreeThirdRaw4 s j.1 j.2.1) (fun _ => 1) z
  let b₀ (j : TaggedThirdPhysicalPlacement4 dn) := taggedThirdDaughterMovingMass4 (P := P) X M n j t
  let d₀ (j : TaggedThirdPhysicalPlacement4 dn) :=
    taggedThirdDaughterMovingTangent4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A n j t
  let E (j : TaggedThirdPhysicalPlacement4 dn) := Complex.exp (-(m j.1)*(s:ℝ))
  let S := taggedThirdSignedEndpointSource4 (P := P) (X t) M δ r H n x
  have hSub : S = D x - ∑ j : TaggedThirdPhysicalPlacement4 dn, (E j*((b₀ j).1*(b₀ j).2))*ν j := by
    have h := taggedThirdSignedEndpointSource4_eq_raw_sub (P := P) (X t) M hδ hδh hr m n z hFl hFr
    unfold S
    rw [h,hD,Fintype.sum_sigma]
    apply congrArg (wilsonCompleteConnectorSum (P := P) (X t) H dn x - ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
    let w : TaggedThirdPhysicalPlacement4 dn := ⟨i,f,j⟩
    let B := taggedThirdBinarySplit4 i f
    have hFL := (hFl i f j).1
    have hFR := (hFr i f j).1
    have hLeft := taggedEndpointRelativeMass_eq_port
      ((wilsonCanonicalEndpointOrder 2 (by decide)).trans (((taggedWilsonTwoSlotEquiv4 B.1
        (Finset.card_singleton _)).prodCongr (Equiv.refl Bool)).trans (wilsonLeftEndpointIndex B.1)))
      _ hFL (hFl i f j).2
    have hRight := taggedEndpointRelativeMass_eq_port
      ((wilsonCanonicalEndpointOrder 2 (by decide)).trans (((taggedWilsonTwoSlotEquiv4 (hierarchyRemaining i \ B.1)
        (taggedThird_binary22_complement_card4 i B (Finset.card_singleton _))).prodCongr (Equiv.refl Bool)).trans
          (wilsonRightEndpointIndex (hierarchyRemaining i \ B.1)))) _ hFR (hFr i f j).2
    have hMass : (b₀ w).1*(b₀ w).2 = taggedDaughterMassProduct4 (P := P) (X t) dn i j.1.1 j.1.2 B.1 := by
      unfold b₀ taggedThirdDaughterMovingMass4
      dsimp only [w]
      rw [hLeft,hRight,taggedWilsonLeftDegreeProfile4_binary (X t) M i B ⟨n,j⟩,
        taggedWilsonRightDegreeProfile4_binary (X t) M i B ⟨n,j⟩]
      rfl
    change (Complex.exp (-(m i)*(r^2:ℝ))*_) * _ = (E w*((b₀ w).1*(b₀ w).2))*ν w
    rw [hMass]
    unfold E ν
    rw [hs]
    ring
  change D x - (∑ j : TaggedThirdPhysicalPlacement4 dn,
    (((d₀ j).1*(b₀ j).2+(b₀ j).1*(d₀ j).2)*μ j+((b₀ j).1*(b₀ j).2)*ν j)) =
    S + ∑ j : TaggedThirdPhysicalPlacement4 dn, (
      (E j-1)*((b₀ j).1*(b₀ j).2)*ν j - ((d₀ j).1*(b₀ j).2+(b₀ j).1*(d₀ j).2)*μ j)
  rw [hSub]
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

end PAM4D

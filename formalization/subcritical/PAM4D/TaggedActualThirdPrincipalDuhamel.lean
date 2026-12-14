import PAM4D.TaggedThirdDaughterEvolution
import PAM4D.TaggedThirdRawSourceIdentity
import PAM4D.TaggedActualShortSource

/-! The exact principal C₃ Duhamel equation with the physical covariance products. -/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)
local notation "WZ" => (Fin 6 → T)
local instance taggedActualThirdPrincipalFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

abbrev TaggedThirdPhysicalPlacement4 (n : Fin 3 → ℕ) :=
  Σ i : Fin 3, Bool × WilsonDegreeSplit n i

def taggedThirdDaughterMovingMass4 (X : ℝ → Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (n : Fin 3 → Fin (M+1)) (j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ)))
    (v : ℝ) : ℂ × ℂ :=
  let i := j.1
  let J := taggedThirdBinarySplit4 i j.2.1
  let J' := hierarchyRemaining i \ J.1
  let hJ₁ : J.1.card = 1 := Finset.card_singleton _
  let hJ₂ := taggedThird_binary22_complement_card4 i J hJ₁
  let w : TaggedBinaryDegreeIndex M i := ⟨n,j.2.2⟩
  let p := taggedBinaryDegreePair M i J.1 w
  let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
  let eL := e₀.trans (((taggedWilsonTwoSlotEquiv4 J.1 hJ₁).prodCongr (Equiv.refl Bool)).trans
    (wilsonLeftEndpointIndex J.1))
  let eR := e₀.trans (((taggedWilsonTwoSlotEquiv4 J' hJ₂).prodCongr (Equiv.refl Bool)).trans
    (wilsonRightEndpointIndex J'))
  ((∫ z, wilsonEndpointRelativeProfile eL (taggedWilsonLeftDegreeProfile4 (P := P) (X v) i J.1 p.1) z),
    (∫ z, wilsonEndpointRelativeProfile eR (taggedWilsonRightDegreeProfile4 (P := P) (X v) i J' p.2) z))

def taggedThirdDaughterMovingTangent4
    (m : Fin 3 → ℂ) (G Q : Fin 3 → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (n : Fin 3 → Fin (M+1)) (j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ))) (v : ℝ) : ℂ × ℂ :=
  let i := j.1
  let J := taggedThirdBinarySplit4 i j.2.1
  let J' := hierarchyRemaining i \ J.1
  let hJ₁ : J.1.card = 1 := Finset.card_singleton _
  let hJ₂ := taggedThird_binary22_complement_card4 i J hJ₁
  let w : TaggedBinaryDegreeIndex M i := ⟨n,j.2.2⟩
  let p := taggedBinaryDegreePair M i J.1 w
  let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
  let eL := taggedWilsonTwoSlotEquiv4 J.1 hJ₁
  let eR := taggedWilsonTwoSlotEquiv4 J' hJ₂
  let aL := wilsonBinarySlotLabel i ∘ eL
  let aR := wilsonBinarySlotLabel i ∘ eR
  let bL := fun k => (p.1 (wilsonBlockInsertEquiv i J.1 (wilsonBlock_not_root i J) (eL k)):ℕ)
  let bR := fun k => (p.2 (wilsonBlockInsertEquiv i J' (wilsonComplement_not_root i J.1) (eR k)):ℕ)
  let S (a : Fin 2 → Fin 3) (b : Fin 2 → ℕ) :=
    wilsonLogEndpointSource (P := P) (u := 1) (by simp) (by simp) (m ∘ a) (G ∘ a) (Q ∘ a)
      (fun _ => M) b (ρ := ρ) (γ := γ) hε hδ A v
  ((∫ z, wilsonEndpointRelativeProfile e₀ (S aL bL) z),
   (∫ z, wilsonEndpointRelativeProfile e₀ (S aR bR) z))

def taggedThirdPrincipalPhysical4 (X : ℝ → Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (ε δ : ℝ) (n : Fin 3 → Fin (M+1)) (v : ℝ) (z : Z) : ℂ :=
  ∑ j : TaggedThirdPhysicalPlacement4 (fun w => (n w:ℕ)),
    let b := taggedThirdDaughterMovingMass4 (P := P) X M n j v
    let s := taggedHeatClock ε v
    (b.1*b.2) * compactRelativeMeasureSmoothing4 L (δ*s) (taggedFreeThirdRaw4 s j.1 j.2.1) (fun _ => 1) z

def taggedThirdPrincipalPhysicalTangent4 (X : ℝ → Fin 3 → ℕ → T → T → Ω → ℂ)
    (m : Fin 3 → ℂ) (G Q : Fin 3 → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (n : Fin 3 → Fin (M+1)) (v : ℝ) (z : Z) : ℂ :=
  ∑ j : TaggedThirdPhysicalPlacement4 (fun w => (n w:ℕ)),
    let b := taggedThirdDaughterMovingMass4 (P := P) X M n j v
    let d := taggedThirdDaughterMovingTangent4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A n j v
    let s := taggedHeatClock ε v
    (d.1*b.2+b.1*d.2) * compactRelativeMeasureSmoothing4 L (δ*s) (taggedFreeThirdRaw4 s j.1 j.2.1) (fun _ => 1) z +
    (b.1*b.2) * compactRelativeMeasureSmoothing4 L (δ*s) (taggedFreeThirdRawDerivative4 s j.1 j.2.1) (fun _ => 1) z

set_option maxHeartbeats 3100000 in
theorem taggedThirdPrincipalPhysical4_duhamel (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (m : Fin 3 → ℂ) {G Q : Fin 3 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (n : Fin 3 → Fin (M+1)) {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hδh : δ < 1 / 2) (ht₀ : 0 < t) (ht : t < wilsonShortEnd ε ρ) :
    let X (v : ℝ) := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A v
    let b := taggedThirdDaughterMovingMass4 (P := P) X M n
    let d := taggedThirdDaughterMovingTangent4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A n
    let F := taggedThirdPrincipalPhysical4 (P := P) X M ε δ n
    let D := taggedThirdPrincipalPhysicalTangent4 (P := P) X m G Q M (ρ := ρ) (γ := γ) hε hδ A n
    let r := wilsonLogRadius ε
    ∀ C : ℝ, 0 ≤ C →
      (∀ j v, v ∈ Icc 0 t → ‖(d j v).1*(b j v).2+(b j v).1*(d j v).2‖ ≤ C) →
      ∀ x : WZ, IntegrableOn (fun v => wilsonExteriorHeatTransport (δ*(r t^2-r v^2))
          (wilsonRelativeLift (D v)) x) (Ioo 0 t) ∧
        wilsonRelativeLift (F t) x =
          wilsonExteriorHeatTransport (δ*(r t^2-ε^2)) (wilsonRelativeLift (F 0)) x +
            ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (wilsonRelativeLift (D v)) x := by
  intro X b d F D r C hC hBd x
  let I := TaggedThirdPhysicalPlacement4 (fun w => (n w:ℕ))
  have hDeriv (j : I) (v : ℝ) (hv : v ∈ Icc 0 t) :
      HasDerivAt (fun v => (b j v).1*(b j v).2)
        ((d j v).1*(b j v).2+(b j v).1*(d j v).2) v := by
    have hvS := hv.2.trans_lt ht
    have hvF : v < wilsonFullEnd ε ρ γ := hvS.trans (by unfold wilsonFullEnd; exact lt_add_of_pos_right _ (by positivity))
    obtain ⟨hvE,_⟩ := wilsonHeatTime_short_exact hε hρ (γ := γ) hvS
    have hvR := wilsonRadius_heatTime hε hρ hγ hvF
    have hvθ : 0 < ((1:ℂ)*(wilsonHeatTime ε ρ γ v:ℂ)-
        (2*δ*wilsonRadius ρ γ (wilsonHeatTime ε ρ γ v)^2:ℝ)).re := by
      rw [hvR,hvE]
      simp only [one_mul,Complex.sub_re,Complex.ofReal_re,wilsonLogRadius]
      rw [show (ε*Real.exp v)^2-2*δ*(ε*Real.exp v)^2 = (1-2*δ)*(ε*Real.exp v)^2 by ring]
      exact mul_pos (by linarith) (by positivity)
    let i := j.1
    let J := taggedThirdBinarySplit4 i j.2.1
    let J' := hierarchyRemaining i \ J.1
    let w : TaggedBinaryDegreeIndex M i := ⟨n,j.2.2⟩
    let p := taggedBinaryDegreePair M i J.1 w
    have h₁ := taggedWilsonDaughterCovariance4_hasDerivAt hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      (u := 1) (by simp) (by simp) m hG hQ M hε hρ hγ hδ hvF hvS.ne hvθ i J.1
      (wilsonBlock_not_root i J) (Finset.card_singleton _) p.1
    have h₂ := taggedWilsonDaughterCovariance4_hasDerivAt hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      (u := 1) (by simp) (by simp) m hG hQ M hε hρ hγ hδ hvF hvS.ne hvθ i J'
      (wilsonComplement_not_root i J.1) (taggedThird_binary22_complement_card4 i J (Finset.card_singleton _)) p.2
    exact h₁.1.mul h₂.2
  have h := taggedThirdPrincipal4_sum_duhamel (L := L) (Finset.univ : Finset I) hε hδ ht₀
    (fun j => j.1) (fun j => j.2.1) (fun j v => (b j v).1*(b j v).2)
    (fun j v => (d j v).1*(b j v).2+(b j v).1*(d j v).2) (fun j _ v hv => hDeriv j v hv) hC
    (fun j _ v hv => hBd j v hv) x
  have hs (v : ℝ) : taggedHeatClock ε v = (r v)^2 := by
    unfold taggedHeatClock r wilsonLogRadius
    rw [mul_pow,← Real.exp_nat_mul]
    rfl
  have h₀ : taggedHeatClock ε 0 = ε^2 := by simp [taggedHeatClock]
  let Causal (clock : ℝ → ℝ) :=
    IntegrableOn (fun v => wilsonExteriorHeatTransport (δ*(clock t-clock v))
          (wilsonRelativeLift (D v)) x) (Ioo 0 t) ∧
      wilsonRelativeLift (F t) x = wilsonExteriorHeatTransport (δ*(clock t-clock 0))
        (wilsonRelativeLift (F 0)) x +
          ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (δ*(clock t-clock v))
            (wilsonRelativeLift (D v)) x
  have hCausal : Causal (taggedHeatClock ε) := by
    unfold Causal F D taggedThirdPrincipalPhysical4 taggedThirdPrincipalPhysicalTangent4
    exact h
  have hCausal' : Causal (fun v => (r v)^2) := (congrArg Causal (funext hs)).mp hCausal
  have hr₀ : (r 0)^2 = ε^2 := (hs 0).symm.trans h₀
  unfold Causal at hCausal'
  simpa only [hr₀] using hCausal'

end PAM4D

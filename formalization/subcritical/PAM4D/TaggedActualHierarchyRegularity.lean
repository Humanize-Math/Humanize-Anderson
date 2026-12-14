import PAM4D.WilsonPhysicalSourceSum
import PAM4D.WilsonRetainedSourceAggregation

/-! Joint continuity and stationarity of the actual daughter endpoint arrays. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 850000 in
theorem taggedActualWilsonDaughters4_regular
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (i : V) (a b : ℕ) (J : Finset V) :
    let X (i : V) (j : ℕ) (x y : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) (M i) j hτ s (A ω) x y
    let F := wilsonUpwardEndpointFamily (P := P) X i n a b
    let G₁ := wilsonLeftEndpointFamily (P := P) X i n a J
    let G₂ := wilsonRightEndpointFamily (P := P) X i n b J
    (Continuous F ∧ ∀ x z, F (fun j => x+z j) = F z) ∧
      (Continuous G₁ ∧ ∀ x z, G₁ (fun j => x+z j) = G₁ z) ∧
      (Continuous G₂ ∧ ∀ x z, G₂ (fun j => x+z j) = G₂ z) := by
  intro X F G₁ G₂
  have hReg {I E : Type} [Fintype I] (root : I) (d : I → V) (e : I×Bool → E) (n : I → ℕ) :
      let Z (z : E → T) := wilsonSlotEndpointFamily (P := P) X d n (z ∘ e)
      Continuous Z ∧ ∀ a z, Z (fun j => a+z j) = Z z :=
    (wilsonEndpointFamily_actual_regular root d e hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe m hτ s hG hQ M n).2
  constructor
  · let d := wilsonUpwardSlotLabel i
    let j (v : Option (Option (WilsonOtherSlot i))) := v.elim a (fun w => w.elim b fun k => n k.1)
    have h := hReg none d (wilsonUpwardEndpointIndex i) j
    have he : F = fun z => wilsonSlotEndpointFamily (P := P) X d j (z ∘ wilsonUpwardEndpointIndex i) := by
      funext z
      unfold F wilsonUpwardEndpointFamily wilsonSlotEndpointFamily
      apply congrArg (fun f => wilsonEndpointFamily (P := P) f (z ∘ wilsonUpwardEndpointIndex i))
      funext v
      rcases v with (_ | _ | v) <;> rfl
    rw [he]
    exact h
  · let d := wilsonBinarySlotLabel (A := J) i
    let k (v : Option (WilsonBlockSlot J)) (j : ℕ) := v.elim j (fun w => n w.1)
    have h₁ := hReg none d (wilsonLeftEndpointIndex J) (fun v => k v a)
    have h₂ := hReg none d (wilsonRightEndpointIndex J) (fun v => k v b)
    have he₁ : G₁ = fun z => wilsonSlotEndpointFamily (P := P) X d (fun v => k v a) (z ∘ wilsonLeftEndpointIndex J) := by
      funext z
      unfold G₁ wilsonLeftEndpointFamily wilsonSlotEndpointFamily
      apply congrArg (fun f => wilsonEndpointFamily (P := P) f (z ∘ wilsonLeftEndpointIndex J))
      funext v
      cases v <;> rfl
    have he₂ : G₂ = fun z => wilsonSlotEndpointFamily (P := P) X d (fun v => k v b) (z ∘ wilsonRightEndpointIndex J) := by
      funext z
      unfold G₂ wilsonRightEndpointFamily wilsonSlotEndpointFamily
      apply congrArg (fun f => wilsonEndpointFamily (P := P) f (z ∘ wilsonRightEndpointIndex J))
      funext v
      cases v <;> rfl
    rw [he₁,he₂]
    exact ⟨h₁,h₂⟩

end PAM4D

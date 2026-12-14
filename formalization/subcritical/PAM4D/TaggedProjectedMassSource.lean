import PAM4D.TaggedProjectedArray
import PAM4D.TaggedProjectedIntegrability

/-!
# Grouped anchored mass of the actual short-clock two-tag source
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)] {B : ℝ}
local notation "T" => PAMTorus L

section Splits

variable {V : Type} [Fintype V]
local notation "Z" => (V × Bool → T)

def taggedRootedUpIntegrand4 (X : V → ℕ → T → T → Ω → ℂ) (n : V → ℕ)
    (i : V) (a b : ℕ) (H : T → ℂ) (z : Z) (p : T × T) : ℂ :=
  H (p.1-p.2) * wilsonTwoRootDensity (P := P) (fun j => X j (n j) (z (j,false)) (z (j,true)))
    (X i a (z (i,false)) p.1) (X i b p.2 (z (i,true))) (hierarchyRemaining i)

def taggedRootedBinaryIntegrand4 (X : V → ℕ → T → T → Ω → ℂ) (n : V → ℕ)
    (i : V) (a b : ℕ) (H : T → ℂ) (D : Finset V) (z : Z) (p : T × T) : ℂ :=
  H (p.1-p.2) * (wilsonOneRootDensity (P := P) (fun j => X j (n j) (z (j,false)) (z (j,true)))
      (X i a (z (i,false)) p.1) D *
    wilsonOneRootDensity (P := P) (fun j => X j (n j) (z (j,false)) (z (j,true)))
      (X i b p.2 (z (i,true))) (hierarchyRemaining i \ D))

def taggedDaughterMassProduct4 (X : V → ℕ → T → T → Ω → ℂ) (n : V → ℕ)
    (i : V) (a b : ℕ) (D : Finset V) : ℂ :=
  (∫ z : WilsonBlockExterior D → T,
      wilsonLeftEndpointFamily (P := P) X i n a D (unoptionEndpoints (z,0))) *
    (∫ z : WilsonBlockExterior (hierarchyRemaining i \ D) → T,
      wilsonRightEndpointFamily (P := P) X i n b (hierarchyRemaining i \ D) (unoptionEndpoints (z,0)))

omit [IsProbabilityMeasure P] [Fact (0 < L)] in
private theorem taggedRootedBinaryIntegrand4_eq_placed (X : V → ℕ → T → T → Ω → ℂ) (n : V → ℕ)
    (i : V) (a b : ℕ) (H : T → ℂ) (D : Finset V) (hD : D ⊆ hierarchyRemaining i) (z : Z) (p : T × T) :
    let e := wilsonBinaryExteriorIndex i D hD
    taggedRootedBinaryIntegrand4 (P := P) X n i a b H D z p =
      wilsonLeftEndpointFamily (P := P) X i n a D (unoptionEndpoints (z ∘ e ∘ Sum.inl,p.1)) *
        H (p.1-p.2) * wilsonRightEndpointFamily (P := P) X i n b (hierarchyRemaining i \ D)
          (unoptionEndpoints (z ∘ e ∘ Sum.inr,p.2)) := by
  intro e
  rw [wilsonLeftEndpointFamily_apply, wilsonRightEndpointFamily_apply]
  unfold taggedRootedBinaryIntegrand4
  ring

end Splits

def taggedThirdStochasticRelative4 (X : Fin 2 → ℕ → T → T → Ω → ℂ) (n : Fin 2 → ℕ)
    (i : Fin 2) (a b : ℕ) (z : Fin 5 → T) : ℂ :=
  wilsonUpwardEndpointFamily (P := P) X i n a b (Fin.cons 0 z ∘ (taggedUpwardEndpointOrder4 i).symm)

/-- One finite degree of the exact normalized short source. The upward
test acts on the actual third cumulant. Each binary daughter contributes
its independent anchored mass at its own insertion degree. -/
def taggedCovarianceShortDegreeSource4 (X : Fin 2 → ℕ → T → T → Ω → ℂ) (n : Fin 2 → ℕ)
    (m : Fin 2 → ℂ) (δ r : ℝ) : ℂ :=
  ∑ i, ∑ j : {ab // ab ∈ antidiagonal (n i)},
    (taggedThirdDefectUpwardMass4 δ r (m i) 0 1 (taggedThirdStochasticRelative4 (P := P) X n i j.1.1 j.1.2) +
      (2*r^2 : ℝ) * Complex.exp (-(m i) * (r^2 : ℝ)) *
        ∑ D ∈ (hierarchyRemaining i).powerset, taggedDaughterMassProduct4 (P := P) X n i j.1.1 j.1.2 D)

set_option maxHeartbeats 1500000 in
theorem wilsonEndpointSource_short_integral_mass
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (sample : Ω → C(T, ℂ)) (hSample : ∀ᵐ ω ∂P, ∀ a, sample ω a = (ξ a ω : ℂ))
    (m : Fin 2 → ℂ) {δ r : ℝ} (hδ : δ < 1 / 2) (hr : 0 < r) (hTime : 0 < δ*r^2)
    {G Q : Fin 2 → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M n : Fin 2 → ℕ) :
    let X (i : Fin 2) (j : ℕ) (x y : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) (M i) j
        hTime (r^2) (sample ω) x y
    (∫ z : Fin 2 × Bool → T, wilsonEndpointSourceWithConnector4 (P := P) (u := 1) (by simp) (by simp)
      m G Q M n hTime (r^2) sample (fun i => z (i,false)) (fun i => z (i,true))
        (fun i => taggedMixed22Head4 δ r (m i))) =
      (L^4 : ℝ) • taggedCovarianceShortDegreeSource4 (P := P) X n m δ r := by
  intro X
  let Z := Fin 2 × Bool → T
  let ν : Measure (T × T) := (volume : Measure T).prod volume
  let H (i : Fin 2) := taggedMixed22Head4 (L := L) δ r (m i)
  let J (i : Fin 2) := {ab // ab ∈ antidiagonal (n i)}
  let U (i : Fin 2) (j : J i) := taggedRootedUpIntegrand4 (P := P) X n i j.1.1 j.1.2 (H i)
  let D (i : Fin 2) (j : J i) (S : Finset (Fin 2)) :=
    taggedRootedBinaryIntegrand4 (P := P) X n i j.1.1 j.1.2 (H i) S
  have hRegular (i : Fin 2) (j : J i) := wilsonShortEndpointSources4_integrable hL W hφ hcφ hφM hB
    ξ hξ hVersion sample hSample m hδ hr hTime hG hQ M n i j.1.1 j.1.2
  have hUp (i : Fin 2) (j : J i) (z : Z) : Integrable (U i j z) ν := by
    simpa only [U, taggedRootedUpIntegrand4, wilsonUpwardEndpointFamily_apply] using (hRegular i j).1.2 z
  have hBin (i : Fin 2) (j : J i) (S : Finset (Fin 2)) (hS : S ∈ (hierarchyRemaining i).powerset)
      (z : Z) : Integrable (D i j S z) ν := by
    have hSubset := Finset.mem_powerset.mp hS
    have hEq := funext (taggedRootedBinaryIntegrand4_eq_placed (P := P) X n i j.1.1 j.1.2 (H i) S hSubset z)
    change Integrable (taggedRootedBinaryIntegrand4 (P := P) X n i j.1.1 j.1.2 (H i) S z) ν
    rw [hEq]
    exact (hRegular i j).2 S hSubset |>.2 z
  have hUpOuter (i : Fin 2) (j : J i) : Integrable (fun z : Z => ∫ p, U i j z p ∂ν) := by
    have hEq : (fun z : Z => ∫ p, U i j z p ∂ν) =
        endpointUpwardSource (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) (H i) :=
      funext fun z => (wilsonUpwardEndpointSource_eq (P := P) X i n j.1.1 j.1.2 (H i) z).symm
    rw [hEq]
    exact (hRegular i j).1.1
  have hBinOuter (i : Fin 2) (j : J i) (S : Finset (Fin 2)) (hS : S ∈ (hierarchyRemaining i).powerset) :
      Integrable (fun z : Z => ∫ p, D i j S z p ∂ν) := by
    have hSubset := Finset.mem_powerset.mp hS
    have h := (hRegular i j).2 S hSubset |>.1
    simpa only [D, taggedRootedBinaryIntegrand4, wilsonBinaryEndpointSource_eq] using h
  let V (i : Fin 2) (j : J i) (z : Z) := (∫ p, U i j z p ∂ν) +
    ∑ S ∈ (hierarchyRemaining i).powerset, ∫ p, D i j S z p ∂ν
  have hV (i : Fin 2) (j : J i) : Integrable (V i j) :=
    (hUpOuter i j).add (integrable_finset_sum _ (fun S hS => hBinOuter i j S hS))
  have hFormula (z : Z) : wilsonEndpointSourceWithConnector4 (P := P) (u := 1) (by simp) (by simp)
      m G Q M n hTime (r^2) sample (fun i => z (i,false)) (fun i => z (i,true)) H =
      ∑ i, ∑ j : J i, V i j z := by
    unfold wilsonEndpointSourceWithConnector4
    dsimp only
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_add, Finset.mul_sum]
    let W (j : J i) (p : T × T) := U i j z p + ∑ S ∈ (hierarchyRemaining i).powerset, D i j S z p
    have hWI (j : J i) : Integrable (W j) ν := (hUp i j z).add
      (integrable_finset_sum _ fun S hS => hBin i j S hS z)
    change (∫ p, ∑ j : J i, W j p ∂ν) = _
    rw [integral_finset_sum _ (fun j _ => hWI j)]
    apply Finset.sum_congr rfl
    intro j _
    change (∫ p, U i j z p + ∑ S ∈ (hierarchyRemaining i).powerset, D i j S z p ∂ν) = _
    refine (integral_add (hUp i j z) (integrable_finset_sum _ fun S hS => hBin i j S hS z)).trans ?_
    have hSum := integral_finset_sum ((hierarchyRemaining i).powerset) (fun S hS => hBin i j S hS z)
    exact congrArg ((∫ p, U i j z p ∂ν) + ·) hSum
  change (∫ z : Z, wilsonEndpointSourceWithConnector4 (P := P) (u := 1) _ _ m G Q M n hTime
    (r^2) sample (fun i => z (i,false)) (fun i => z (i,true)) H) = _
  rw [show (∫ z : Z, wilsonEndpointSourceWithConnector4 (P := P) (u := 1) _ _ m G Q M n hTime
    (r^2) sample (fun i => z (i,false)) (fun i => z (i,true)) H) = ∫ z : Z, ∑ i, ∑ j : J i, V i j z from
      integral_congr_ae (.of_forall hFormula)]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hV i j))]
  unfold taggedCovarianceShortDegreeSource4
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum, integral_finset_sum _ (fun j _ => hV i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold V
  rw [integral_add (hUpOuter i j) (integrable_finset_sum _ fun S hS => hBinOuter i j S hS),
    integral_finset_sum _ (fun S hS => hBinOuter i j S hS), smul_add]
  congr 1
  · exact wilsonUpwardEndpoint_actual_short_mass hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
      m hδ hr hTime hG hQ M n i j.1.1 j.1.2
  · rw [Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    exact wilsonBinaryEndpoint_actual_short_mass hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
      m hδ hr hTime hG hQ M n i j.1.1 j.1.2 S (Finset.mem_powerset.mp hS)

/-- Sum of the physical projected sources in the finite two-tag algebra. -/
def taggedCovarianceShortMassSource4 (X : Fin 2 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (m : Fin 2 → ℂ) (δ r : ℝ) : TaggedL1Algebra M :=
  ∑ n ∈ taggedProjectionDegreeTuples (V := Fin 2) M,
    taggedCovarianceShortDegreeSource4 (P := P) X (fun i => (n i : ℕ)) m δ r •
      taggedSlotMonomial M id (fun i => (n i : ℕ))

set_option maxHeartbeats 1300000 in
/-- The derivative of the actual retained zero-frequency two-tag
covariance on the real short clock, with the original Haar volume
removed. The finite source preserves the actual split degrees, the
incident mass, and the anchored stochastic third profiles. -/
theorem taggedProjectedCovariance4_hasDerivAt_real_short_mass
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (sample : Ω → C(T, ℂ)) (hSample : ∀ᵐ ω ∂P, ∀ a, sample ω a = (ξ a ω : ℂ))
    (hA : StronglyMeasurable sample) (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖sample ω‖) ^ d) P)
    (m : Fin 2 → ℂ) {G Q : Fin 2 → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M : ℕ) {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (ht : t < wilsonShortEnd ε ρ) :
    let r := ε * Real.exp t
    let hτ : 0 < δ * r ^ 2 := by dsimp [r]; positivity
    let X (i : Fin 2) (j : ℕ) (x y : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) M j
        hτ (r^2) (sample ω) x y
    HasDerivAt (fun v => taggedProjectedCovariance4 (P := P) (u := 1) (by simp) (by simp) m G Q M sample
      (wilsonHeatTime ε ρ γ v)) (taggedCovarianceShortMassSource4 (P := P) X M m δ r) t := by
  intro r hτ X
  let H (i : Fin 2) := taggedMixed22Head4 (L := L) δ r (m i)
  have hr : 0 < r := by dsimp [r]; positivity
  have hDeriv := taggedProjectedCovariance4_hasDerivAt_real_short (P := P)
    m hG hQ M sample hA hMom hε hρ hγ hδ hδh ht
  change HasDerivAt _ (taggedProjectedCovarianceConnectorSource4 (P := P) (u := 1) _ _ m G Q M hτ
    (r^2) sample H) t at hDeriv
  have hSource : taggedProjectedCovarianceConnectorSource4 (P := P) (u := 1) (by simp) (by simp)
      m G Q M hτ (r^2) sample H = taggedCovarianceShortMassSource4 (P := P) X M m δ r := by
    rw [taggedProjectedCovarianceConnectorSource4_eq_arrayIntegral]
    have hMass (n : Fin 2 → Fin (M+1)) := wilsonEndpointSource_short_integral_mass hL W hφ hcφ hφM hB
      ξ hξ hVersion sample hSample m hδh hr hτ hG hQ (fun _ => M) (fun i => (n i : ℕ))
    simp_rw [H, hMass]
    unfold taggedCovarianceShortMassSource4
    have hSmul (x : ℂ) (y : TaggedL1Algebra M) : ((L^4 : ℝ) • x) • y = (L^4 : ℝ) • (x • y) :=
      smul_assoc (L^4 : ℝ) x y
    simp_rw [hSmul, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Fact.out : 0 < L).ne'), one_smul]
    rfl
  exact hSource ▸ hDeriv

end PAM4D

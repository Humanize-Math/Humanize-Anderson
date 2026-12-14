import PAM4D.WilsonEndpointHierarchy
import PAM4D.EndpointAnchoredSources
import PAM4D.EndpointNormReindex

/-!
# Exact endpoint label allocation of each Wilson split
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {V : Type*} [Fintype V]

abbrev WilsonOtherSlot (i : V) := {j : V // j ∈ hierarchyRemaining i}
abbrev WilsonBlockSlot (A : Finset V) := {j : V // j ∈ A}
abbrev WilsonBlockExterior (A : Finset V) := Option (WilsonBlockSlot A × Bool)

private theorem mem_hierarchyRest {i j : V} (h : j ≠ i) : j ∈ hierarchyRemaining i :=
  Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩

/-- In the upward source, both attachment points belong to the same
enlarged cumulant and all original exterior endpoints survive. -/
def wilsonUpwardEndpointIndex (i : V) :
    (Option (Option (WilsonOtherSlot i)) × Bool) ≃ Option (Option (V × Bool)) where
  toFun
    | (none, false) => some (some (i, false))
    | (none, true) => some none
    | (some none, false) => none
    | (some none, true) => some (some (i, true))
    | (some (some j), b) => some (some (j.1, b))
  invFun
    | none => (some none, false)
    | some none => (none, true)
    | some (some (j, b)) =>
      if h : j = i then if b then (some none, true) else (none, false)
      else (some (some ⟨j, mem_hierarchyRest h⟩), b)
  left_inv := by
    rintro ⟨(_ | _ | j), b⟩
    · cases b <;> simp
    · cases b <;> simp
    · simp [Finset.ne_of_mem_erase j.property]
  right_inv := by
    rintro (_ | _ | ⟨j, b⟩)
    · rfl
    · rfl
    · by_cases h : j = i
      · subst j
        cases b <;> simp
      · simp [h]

/-- Left daughter attachment is its right endpoint. -/
def wilsonLeftEndpointIndex (A : Finset V) :
    (Option (WilsonBlockSlot A) × Bool) ≃ Option (WilsonBlockExterior A) where
  toFun
    | (none, false) => some none
    | (none, true) => none
    | (some j, b) => some (some (j, b))
  invFun
    | none => (none, true)
    | some none => (none, false)
    | some (some (j, b)) => (some j, b)
  left_inv := by rintro ⟨(_ | _), (_ | _)⟩ <;> rfl
  right_inv := by rintro (_ | _ | ⟨_, _⟩) <;> rfl

/-- Right daughter attachment is its left endpoint. -/
def wilsonRightEndpointIndex (A : Finset V) :
    (Option (WilsonBlockSlot A) × Bool) ≃ Option (WilsonBlockExterior A) where
  toFun
    | (none, false) => none
    | (none, true) => some none
    | (some j, b) => some (some (j, b))
  invFun
    | none => (none, false)
    | some none => (none, true)
    | some (some (j, b)) => (some j, b)
  left_inv := by rintro ⟨(_ | _), (_ | _)⟩ <;> rfl
  right_inv := by rintro (_ | _ | ⟨_, _⟩) <;> rfl

private theorem mem_wilsonComplement {i j : V} {A : Finset V} (h : j ≠ i) (hA : j ∉ A) :
    j ∈ hierarchyRemaining i \ A := Finset.mem_sdiff.mpr ⟨mem_hierarchyRest h, hA⟩

/-- The two complete daughter exterior families partition the original
exterior labels. Their special exterior endpoints come from the split slot. -/
def wilsonBinaryExteriorIndex (i : V) (A : Finset V) (hA : A ⊆ hierarchyRemaining i) :
    WilsonBlockExterior A ⊕ WilsonBlockExterior (hierarchyRemaining i \ A) ≃ V × Bool where
  toFun
    | .inl none => (i, false)
    | .inr none => (i, true)
    | .inl (some (j, b)) => (j.1, b)
    | .inr (some (j, b)) => (j.1, b)
  invFun
    | (j, b) =>
      if h : j = i then if b then .inr none else .inl none
      else if hj : j ∈ A then .inl (some (⟨j, hj⟩, b))
      else .inr (some (⟨j, mem_wilsonComplement h hj⟩, b))
  left_inv := by
    rintro ((_ | ⟨j, b⟩) | (_ | ⟨j, b⟩))
    · simp
    · simp [Finset.ne_of_mem_erase (hA j.property), j.property]
    · simp
    · obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp j.property
      simp [Finset.ne_of_mem_erase h₁, h₂]
  right_inv := by
    rintro ⟨j, b⟩
    by_cases h : j = i
    · subst j
      cases b <;> simp
    · by_cases hj : j ∈ A <;> simp [h, hj]

section DensityLayout

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonEndpointFamily {I : Type*} [Fintype I] (X : I → T → T → Ω → ℂ)
    (z : I × Bool → T) : ℂ :=
  uvOrderedCumulant P (fun i ↦ X i (z (i, false)) (z (i, true)))

def wilsonUpwardEndpointFamily (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j₁ j₂ : ℕ) (z : Option (Option (V × Bool)) → T) : ℂ :=
  wilsonEndpointFamily (P := P)
    (fun s : Option (Option (WilsonOtherSlot i)) ↦
      s.elim (X i j₁) (fun t ↦ t.elim (X i j₂) (fun k ↦ X k.1 (n k.1))))
    (z ∘ wilsonUpwardEndpointIndex i)

def wilsonLeftEndpointFamily (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j : ℕ) (A : Finset V) (z : Option (WilsonBlockExterior A) → T) : ℂ :=
  wilsonEndpointFamily (P := P)
    (fun s : Option (WilsonBlockSlot A) ↦ s.elim (X i j) (fun k ↦ X k.1 (n k.1)))
    (z ∘ wilsonLeftEndpointIndex A)

def wilsonRightEndpointFamily (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j : ℕ) (A : Finset V) (z : Option (WilsonBlockExterior A) → T) : ℂ :=
  wilsonEndpointFamily (P := P)
    (fun s : Option (WilsonBlockSlot A) ↦ s.elim (X i j) (fun k ↦ X k.1 (n k.1)))
    (z ∘ wilsonRightEndpointIndex A)

omit [Fact (0 < L)] in
theorem wilsonUpwardEndpointFamily_apply (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j₁ j₂ : ℕ) (z : V × Bool → T) (η ζ : T) :
    wilsonUpwardEndpointFamily (P := P) X i n j₁ j₂ (insertUpwardEndpoints z η ζ) =
      wilsonTwoRootDensity (P := P) (fun j ↦ X j (n j) (z (j, false)) (z (j, true)))
        (X i j₁ (z (i, false)) η) (X i j₂ ζ (z (i, true))) (hierarchyRemaining i) := by
  unfold wilsonUpwardEndpointFamily wilsonEndpointFamily wilsonTwoRootDensity
  congr 1
  funext k
  rcases k with (_ | _ | k) <;> rfl

omit [Fact (0 < L)] in
theorem wilsonLeftEndpointFamily_apply (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j : ℕ) (A : Finset V) (hA : A ⊆ hierarchyRemaining i)
    (z : V × Bool → T) (η : T) :
    wilsonLeftEndpointFamily (P := P) X i n j A
      (unoptionEndpoints (z ∘ wilsonBinaryExteriorIndex i A hA ∘ Sum.inl, η)) =
      wilsonOneRootDensity (P := P) (fun j ↦ X j (n j) (z (j, false)) (z (j, true)))
        (X i j (z (i, false)) η) A := by
  unfold wilsonLeftEndpointFamily wilsonEndpointFamily wilsonOneRootDensity
  congr 1
  funext k
  cases k <;> rfl

omit [Fact (0 < L)] in
theorem wilsonRightEndpointFamily_apply (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j : ℕ) (A : Finset V) (hA : A ⊆ hierarchyRemaining i)
    (z : V × Bool → T) (ζ : T) :
    wilsonRightEndpointFamily (P := P) X i n j (hierarchyRemaining i \ A)
      (unoptionEndpoints (z ∘ wilsonBinaryExteriorIndex i A hA ∘ Sum.inr, ζ)) =
      wilsonOneRootDensity (P := P) (fun j ↦ X j (n j) (z (j, false)) (z (j, true)))
        (X i j ζ (z (i, true))) (hierarchyRemaining i \ A) := by
  unfold wilsonRightEndpointFamily wilsonEndpointFamily wilsonOneRootDensity
  congr 1
  funext k
  cases k <;> rfl

theorem wilsonUpwardEndpointSource_eq (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j₁ j₂ : ℕ) (H : T → ℂ) (z : V × Bool → T) :
    endpointUpwardSource (wilsonUpwardEndpointFamily (P := P) X i n j₁ j₂) H z =
      ∫ p : T × T, H (p.1 - p.2) *
        wilsonTwoRootDensity (P := P) (fun j ↦ X j (n j) (z (j, false)) (z (j, true)))
          (X i j₁ (z (i, false)) p.1) (X i j₂ p.2 (z (i, true))) (hierarchyRemaining i)
        ∂(volume.prod volume) := by
  unfold endpointUpwardSource
  simp_rw [wilsonUpwardEndpointFamily_apply]

theorem wilsonBinaryEndpointSource_eq (X : V → ℕ → T → T → Ω → ℂ) (i : V)
    (n : V → ℕ) (j₁ j₂ : ℕ) (A : Finset V) (hA : A ⊆ hierarchyRemaining i)
    (H : T → ℂ) (z : V × Bool → T) :
    endpointBinarySource (wilsonLeftEndpointFamily (P := P) X i n j₁ A)
        (wilsonRightEndpointFamily (P := P) X i n j₂ (hierarchyRemaining i \ A)) H
        (z ∘ wilsonBinaryExteriorIndex i A hA) =
      ∫ p : T × T, H (p.1 - p.2) *
        (wilsonOneRootDensity (P := P) (fun j ↦ X j (n j) (z (j, false)) (z (j, true)))
          (X i j₁ (z (i, false)) p.1) A *
        wilsonOneRootDensity (P := P) (fun j ↦ X j (n j) (z (j, false)) (z (j, true)))
          (X i j₂ p.2 (z (i, true))) (hierarchyRemaining i \ A)) ∂(volume.prod volume) := by
  unfold endpointBinarySource
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  have hl := wilsonLeftEndpointFamily_apply (P := P) X i n j₁ A hA z p.1
  have hr := wilsonRightEndpointFamily_apply (P := P) X i n j₂ A hA z p.2
  change wilsonLeftEndpointFamily (P := P) X i n j₁ A
      (unoptionEndpoints (z ∘ wilsonBinaryExteriorIndex i A hA ∘ Sum.inl, p.1)) * H (p.1 - p.2) *
    wilsonRightEndpointFamily (P := P) X i n j₂ (hierarchyRemaining i \ A)
      (unoptionEndpoints (z ∘ wilsonBinaryExteriorIndex i A hA ∘ Sum.inr, p.2)) = _
  rw [hl, hr]
  simp only [mul_assoc, mul_left_comm]

end DensityLayout

end PAM4D

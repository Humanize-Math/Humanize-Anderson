import PAM4D.RootedCumulantExpansion
import PAM4D.RG

/-!
# Exact splitting of a product in a finite moment cumulant
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V R 𝕜 : Type*} [DecidableEq V] [CommRing R] [CommRing 𝕜] [Algebra 𝕜 R]

private def sideEmbedding (S : Finset V) : {v : V // v ∈ S} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq V] in
private theorem mem_map_sideEmbedding {S : Finset V} {A : Finset {v : V // v ∈ S}}
    {x : {v : V // v ∈ S}} : x.1 ∈ A.map (sideEmbedding S) ↔ x ∈ A :=
  Finset.mem_map' (f := sideEmbedding S)

private theorem sum_lifted_finsets (S : Finset V) (f : Finset V → 𝕜) :
    letI : DecidableEq {v : V // v ∈ S} := fun a b ↦ Classical.propDecidable (a = b)
    (∑ A : Finset {v : V // v ∈ S}, f (A.map (sideEmbedding S))) =
      ∑ A ∈ S.powerset, f A := by
  refine Finset.sum_bij (fun A _ ↦ A.map (sideEmbedding S)) ?_ ?_ ?_ ?_
  · intro A _
    rw [Finset.mem_powerset]
    rintro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
    exact x.2
  · intro A _ B _ he
    exact Finset.map_injective _ he
  · intro A hA
    have hS := Finset.mem_powerset.mp hA
    refine ⟨A.subtype (· ∈ S), Finset.mem_univ _, ?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_subtype.mp hx
    · intro hv
      exact Finset.mem_map.mpr ⟨⟨v, hS hv⟩, Finset.mem_subtype.mpr hv, rfl⟩
  · exact fun _ _ ↦ rfl

private def liftedKeptEquiv (S : Finset V) (A : Finset {v : V // v ∈ S}) :
    {x : {v : V // v ∈ S} // x ∈ A} ≃ {v : V // v ∈ A.map (sideEmbedding S)} := by
  refine Equiv.ofBijective (fun x ↦ ⟨x.1.1, mem_map_sideEmbedding.mpr x.2⟩) ⟨?_, ?_⟩
  · intro x y he
    have hv : x.1.1 = y.1.1 := congrArg (fun z : {v : V // v ∈ A.map (sideEmbedding S)} ↦ z.1) he
    exact Subtype.ext (Subtype.ext hv)
  · rintro ⟨v, hv⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨⟨x, hx⟩, rfl⟩

private def liftedOmittedEquiv (S : Finset V) (A : Finset {v : V // v ∈ S}) :
    {x : {v : V // v ∈ S} // x ∉ A} ≃ {v : V // v ∈ S \ A.map (sideEmbedding S)} := by
  refine Equiv.ofBijective (fun x ↦ ⟨x.1.1, Finset.mem_sdiff.mpr
    ⟨x.1.2, mt mem_map_sideEmbedding.mp x.2⟩⟩) ⟨?_, ?_⟩
  · intro x y he
    have hv : x.1.1 = y.1.1 :=
      congrArg (fun z : {v : V // v ∈ S \ A.map (sideEmbedding S)} ↦ z.1) he
    exact Subtype.ext (Subtype.ext hv)
  · rintro ⟨v, hv⟩
    obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hv
    exact ⟨⟨⟨v, hvS⟩, mt mem_map_sideEmbedding.mpr hvA⟩, rfl⟩

omit [DecidableEq V] in
private theorem product_subtype_eq (S : Finset V) (Z : V → R) :
    (∏ x : {v : V // v ∈ S}, Z x.1) = ∏ v ∈ S, Z v := by
  rw [Finset.univ_eq_attach]
  exact Finset.prod_attach S Z

omit [DecidableEq V] in
private theorem oneRootCumulant_lifted (E : R →ₗ[𝕜] 𝕜) (x : R) (Z : V → R)
    (S : Finset V) (A : Finset {v : V // v ∈ S}) :
    oneRootCumulant E x (fun v : {v // v ∈ S} ↦ Z v.1) A =
      oneRootCumulant E x Z (A.map (sideEmbedding S)) := by
  unfold oneRootCumulant
  rw [← finiteMomentCumulant_reindex E (Equiv.optionCongr (liftedKeptEquiv S A))]
  congr 1
  funext s
  cases s <;> rfl

omit [DecidableEq V] in
private theorem twoRootCumulant_lifted (E : R →ₗ[𝕜] 𝕜) (x y : R) (Z : V → R)
    (S : Finset V) (A : Finset {v : V // v ∈ S}) :
    twoRootCumulant E x y (fun v : {v // v ∈ S} ↦ Z v.1) A =
      twoRootCumulant E x y Z (A.map (sideEmbedding S)) := by
  unfold twoRootCumulant
  rw [← finiteMomentCumulant_reindex E (Equiv.optionCongr (Equiv.optionCongr (liftedKeptEquiv S A)))]
  congr 1
  funext s
  rcases s with _ | (_ | v) <;> rfl

private theorem product_omitted_lifted (S : Finset V) (A : Finset {v : V // v ∈ S}) (Z : V → R) :
    letI : DecidableEq {v : V // v ∈ S} := fun a b ↦ Classical.propDecidable (a = b)
    (∏ x : {v : {v // v ∈ S} // v ∉ A}, Z x.1.1) =
      ∏ v ∈ S \ A.map (sideEmbedding S), Z v := by
  letI : DecidableEq {v : V // v ∈ S} := fun a b ↦ Classical.propDecidable (a = b)
  exact ((liftedOmittedEquiv S A).prod_comp (fun v ↦ Z v.1)).trans (product_subtype_eq _ Z)

/-- On any finite set the moment with one distinguished slot is the
subset convolution of the rooted cumulant and complementary moments. -/
theorem finiteMomentCumulant_oneRoot_block_expansion (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1)
    (x : R) (Z : V → R) :
    (fun S : Finset V ↦ E (x * ∏ v ∈ S, Z v)) =
      subsetConvolution (oneRootCumulant E x Z) (fun S ↦ E (∏ v ∈ S, Z v)) := by
  funext S
  letI : DecidableEq {v : V // v ∈ S} := fun a b ↦ Classical.propDecidable (a = b)
  let Zs (v : {v : V // v ∈ S}) := Z v.1
  let f (A : Finset V) := oneRootCumulant E x Z A * E (∏ v ∈ S \ A, Z v)
  calc
    _ = E (x * ∏ v : {v : V // v ∈ S}, Zs v) :=
      congrArg (fun z ↦ E (x * z)) (product_subtype_eq S Z).symm
    _ = ∑ A : Finset {v : V // v ∈ S}, oneRootCumulant E x Zs A *
        E (∏ v : {v : {v // v ∈ S} // v ∉ A}, Zs v.1) :=
      finiteMomentCumulant_one_root_expansion E hE x Zs
    _ = ∑ A : Finset {v : V // v ∈ S}, f (A.map (sideEmbedding S)) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      exact congrArg₂ (· * ·) (oneRootCumulant_lifted E x Z S A)
        (congrArg E (product_omitted_lifted S A Z))
    _ = _ := sum_lifted_finsets S f

/-- The two-block expansion on any finite set. This is the actual
partition identity required in the general cumulant product law. -/
theorem finiteMomentCumulant_twoRoot_block_expansion (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1)
    (x y : R) (Z : V → R) :
    (fun S : Finset V ↦ E ((x * y) * ∏ v ∈ S, Z v)) =
      subsetConvolution (twoRootCumulant E x y Z) (fun S ↦ E (∏ v ∈ S, Z v)) +
      subsetConvolution (oneRootCumulant E x Z) (fun S ↦ E (y * ∏ v ∈ S, Z v)) := by
  funext S
  letI : DecidableEq {v : V // v ∈ S} := fun a b ↦ Classical.propDecidable (a = b)
  let Zs (v : {v : V // v ∈ S}) := Z v.1
  let f (A : Finset V) := twoRootCumulant E x y Z A * E (∏ v ∈ S \ A, Z v)
  let g (A : Finset V) := oneRootCumulant E x Z A * E (y * ∏ v ∈ S \ A, Z v)
  calc
    _ = E (x * (y * ∏ v : {v : V // v ∈ S}, Zs v)) := by
      rw [mul_assoc]
      exact congrArg (fun z ↦ E (x * (y * z))) (product_subtype_eq S Z).symm
    _ = (∑ A : Finset {v : V // v ∈ S}, twoRootCumulant E x y Zs A *
        E (∏ v : {v : {v // v ∈ S} // v ∉ A}, Zs v.1)) +
      ∑ A : Finset {v : V // v ∈ S}, oneRootCumulant E x Zs A *
        E (y * ∏ v : {v : {v // v ∈ S} // v ∉ A}, Zs v.1) :=
      finiteMomentCumulant_two_root_expansion E hE x y Zs
    _ = (∑ A : Finset {v : V // v ∈ S}, f (A.map (sideEmbedding S))) +
          ∑ A : Finset {v : V // v ∈ S}, g (A.map (sideEmbedding S)) := by
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun A _ ↦ ?_)
        (Finset.sum_congr rfl fun A _ ↦ ?_)
      · exact congrArg₂ (· * ·) (twoRootCumulant_lifted E x y Z S A)
          (congrArg E (product_omitted_lifted S A Z))
      · exact congrArg₂ (· * ·) (oneRootCumulant_lifted E x Z S A)
          (congrArg (fun z ↦ E (y * z)) (product_omitted_lifted S A Z))
    _ = _ := congrArg₂ (· + ·) (sum_lifted_finsets S f) (sum_lifted_finsets S g)

/-- Exact arbitrary-order product splitting for the finite
moment–cumulant definition, including empty complementary sets. -/
theorem finiteMomentCumulant_product_split (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1)
    (x y : R) (Z : V → R) (S : Finset V) :
    oneRootCumulant E (x * y) Z S = twoRootCumulant E x y Z S +
      ∑ A ∈ S.powerset, oneRootCumulant E x Z A * oneRootCumulant E y Z (S \ A) := by
  exact cumulant_product_from_block_expansions
    (moments := fun A ↦ E (∏ v ∈ A, Z v))
    (by simpa only [Finset.prod_empty] using hE)
    (finiteMomentCumulant_oneRoot_block_expansion E hE y Z)
    (finiteMomentCumulant_oneRoot_block_expansion E hE (x * y) Z)
    (finiteMomentCumulant_twoRoot_block_expansion E hE x y Z) S

end PAM4D

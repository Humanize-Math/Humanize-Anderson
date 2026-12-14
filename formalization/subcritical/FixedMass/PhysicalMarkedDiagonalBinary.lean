import FixedMass.PhysicalMarkedDiagonalCoefficient
import PAM4D.WilsonLowDiagonalCancellation

/-! Relabeling the exterior endpoints of the literal marked binary
source identifies the two diagonal daughters with the two-center tree
insertions. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem product_right_of_left_singleton {I J : Type} [Fintype I] [Fintype J] [Unique I]
    (e : I ⊕ J ≃ Fin 4) (f : Fin 4 → ℂ) :
    (∏ j : J,f (e (.inr j))) = ∏ j ∈ Finset.univ.erase (e (.inl default)),f j := by
  apply Finset.prod_bij (fun i _ => e (.inr i))
  · intro j _
    exact Finset.mem_erase.mpr ⟨fun h => Sum.inr_ne_inl (e.injective h),Finset.mem_univ _⟩
  · intro j _ k _ h
    exact Sum.inr.inj (e.injective h)
  · intro q hq
    obtain h := e.apply_symm_apply q
    cases hq' : e.symm q with
    | inl i =>
      rw [hq',Unique.eq_default i] at h
      exact ((Finset.mem_erase.mp hq).1 h.symm).elim
    | inr j =>
      rw [hq'] at h
      exact ⟨j,Finset.mem_univ _,h⟩
  · intro i _
    rfl

set_option maxHeartbeats 1600000 in
theorem physicalMarkedDiagonalAttachment_eq_leftBinary {I J : Type} [Fintype I] [Fintype J] [Unique I]
    (e : I ⊕ J ≃ Fin 4) (m α τ : ℝ) (b j : ℂ) (markedFirst attachLeft : Bool)
    (hIso : e (.inl default) = physicalMarkedMixedIsolatedEndpoint markedFirst attachLeft)
    (z : Fin 3 → UnitTorus) :
    let t := α*τ
    let x : Fin 4 → UnitTorus := Fin.cons (α := fun _ => UnitTorus) 0 z
    let F (u : Option I → UnitTorus) := j*wilsonFullHeatDiagonal t u
    let G (u : Option J → UnitTorus) := b*wilsonFullHeatDiagonal t u
    endpointBinarySource F G (physicalResidualConnector m α τ) (x ∘ e) =
      physicalMarkedDiagonalAttachment m α τ b j markedFirst attachLeft z := by
  intro t x F G
  let p := compactTorusHeat4 1 t
  let i := physicalMarkedMixedIsolatedEndpoint markedFirst attachLeft
  have hL (u : UnitTorus) :
      wilsonFullHeatDiagonal t (unoptionEndpoints ((x ∘ e) ∘ Sum.inl,u)) =
        ((∫ a,p (x i-a)*p (u-a):ℝ):ℂ) := by
    unfold wilsonFullHeatDiagonal
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall fun a => ?_
    change (∏ k : Option I,(p (unoptionEndpoints ((x ∘ e) ∘ Sum.inl,u) k-a):ℂ)) =
      ((p (x i-a)*p (u-a):ℝ):ℂ)
    rw [Fintype.prod_option,Fintype.prod_unique]
    change (p (u-a):ℂ)*(p (x (e (.inl default))-a):ℂ) = _
    rw [hIso,Complex.ofReal_mul,mul_comm]
  have hR (u : UnitTorus) :
      wilsonFullHeatDiagonal t (unoptionEndpoints ((x ∘ e) ∘ Sum.inr,u)) =
        ((∫ a,p (u-a)*∏ k ∈ Finset.univ.erase i,p (x k-a):ℝ):ℂ) := by
    unfold wilsonFullHeatDiagonal
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall fun a => ?_
    change (∏ k : Option J,(p (unoptionEndpoints ((x ∘ e) ∘ Sum.inr,u) k-a):ℂ)) =
      ((p (u-a)*∏ k ∈ Finset.univ.erase i,p (x k-a):ℝ):ℂ)
    rw [Fintype.prod_option]
    change (p (u-a):ℂ)*(∏ k : J,(p (x (e (.inr k))-a):ℂ)) = _
    rw [product_right_of_left_singleton e (fun k => (p (x k-a):ℂ)),hIso,Complex.ofReal_mul]
    push_cast
    rfl
  unfold endpointBinarySource physicalMarkedDiagonalAttachment
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  dsimp only [F,G]
  rw [hL,hR]
  ring

theorem endpointBinarySource_swap_even {I J : Type*}
    (F : (Option I → UnitTorus) → ℂ) (G : (Option J → UnitTorus) → ℂ) (H : UnitTorus → ℂ)
    (hH : ∀ t, H (-t) = H t) (z : I ⊕ J → UnitTorus) :
    endpointBinarySource F G H z = endpointBinarySource G F H (z ∘ Equiv.sumComm J I) := by
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let e : (UnitTorus × UnitTorus) ≃ᵐ (UnitTorus × UnitTorus) := MeasurableEquiv.prodComm
  have hE : MeasurePreserving e μ μ := Measure.measurePreserving_swap
  let Q (u : UnitTorus × UnitTorus) := G (unoptionEndpoints ((z ∘ Equiv.sumComm J I) ∘ Sum.inl,u.1))*
    H (u.1-u.2)*F (unoptionEndpoints ((z ∘ Equiv.sumComm J I) ∘ Sum.inr,u.2))
  change _ = ∫ u,Q u ∂μ
  rw [← hE.integral_comp' Q]
  unfold endpointBinarySource
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  change F (unoptionEndpoints (z ∘ Sum.inl,u.1))*H (u.1-u.2)*G (unoptionEndpoints (z ∘ Sum.inr,u.2)) =
    G (unoptionEndpoints (z ∘ Sum.inr,u.2))*H (u.2-u.1)*F (unoptionEndpoints (z ∘ Sum.inl,u.1))
  rw [← neg_sub u.1 u.2,hH]
  ring

theorem physicalMarkedDiagonalAttachment_eq_rightBinary {I J : Type} [Fintype I] [Fintype J] [Unique J]
    (e : I ⊕ J ≃ Fin 4) (m α τ : ℝ) (b j : ℂ) (markedFirst attachLeft : Bool)
    (hIso : e (.inr default) = physicalMarkedMixedIsolatedEndpoint markedFirst attachLeft)
    (z : Fin 3 → UnitTorus) :
    let t := α*τ
    let x : Fin 4 → UnitTorus := Fin.cons (α := fun _ => UnitTorus) 0 z
    let F (u : Option I → UnitTorus) := b*wilsonFullHeatDiagonal t u
    let G (u : Option J → UnitTorus) := j*wilsonFullHeatDiagonal t u
    endpointBinarySource F G (physicalResidualConnector m α τ) (x ∘ e) =
      physicalMarkedDiagonalAttachment m α τ b j markedFirst attachLeft z := by
  intro t x F G
  let H := physicalResidualConnector m α τ
  have hH (u : UnitTorus) : H (-u) = H u := by
    dsimp only [H,physicalResidualConnector]
    rw [compactTorusHeat4_even]
  rw [endpointBinarySource_swap_even F G H hH]
  exact physicalMarkedDiagonalAttachment_eq_leftBinary ((Equiv.sumComm J I).trans e) m α τ b j markedFirst attachLeft hIso z

end FixedMass

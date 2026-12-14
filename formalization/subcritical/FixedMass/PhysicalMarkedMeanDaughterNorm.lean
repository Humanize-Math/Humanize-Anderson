import FixedMass.PhysicalMarkedMeanForm
import FixedMass.PhysicalMarkedMeanUpwardNorm
import FixedMass.PhysicalArityProfile
import FixedMass.PhysicalMixedDaughters
import PAM4D.WilsonLowDiagonalCancellation

/-! The projected marked singleton norm is unchanged when the marking
is moved to either binary daughter endpoint. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem wilsonFullHeatDiagonal_relative_eq {I : Type*} [Fintype I] {n : ℕ}
    (e : I ≃ Fin (n+1)) (t : ℝ) (z : Fin n → UnitTorus) :
    wilsonFullHeatDiagonal t (Fin.cons (α := fun _ => UnitTorus) 0 z ∘ e) =
      (compactDiagonalProfile4 1 t z:ℂ) := by
  rw [wilsonFullHeatDiagonal,compactDiagonalProfile4,← integral_complex_ofReal]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  let f (k : Fin (n+1)) : ℂ := compactTorusHeat4 1 t (Fin.cons (α := fun _ => UnitTorus) 0 z k-x)
  change (∏ k : I,f (e k)) = _
  rw [e.prod_comp f,Fin.prod_univ_succ]
  simp only [f,Fin.cons_zero,Fin.cons_succ,zero_sub,compactTorusHeat4_even,Complex.ofReal_mul]
  push_cast <;> rfl

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMean_diagonal_sub_anchoredNorm_eq {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t r M : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hM : 0 ≤ M) (A : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ ω, ‖A ω‖ ≤ M) :
    let F := physicalHeatCumulant P ht (fun _ : Fin 1 => A)
    let e := torusOperatorMode 1 (0:Grid 4)
    let j := ∫ ω,kernelPair (A ω) e e ∂P
    (∀ a x, F ((a+·) ∘ x) = F x) →
    (∀ a (z : UnitTorus × UnitTorus),
      (∫ ω,physicalHeatSmoothedKernel ht (A ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P) →
    endpointAnchoredNorm r 8 (fun x => F x-j*wilsonFullHeatDiagonal t x) =
      ENNReal.ofReal (scaledCumulantNorm 0 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 1 => A) physicalMeanEndpointOrder))) := by
  intro F e j hS hS'
  let G (x : Fin 1 × Bool → UnitTorus) := F x-j*wilsonFullHeatDiagonal t x
  let Z := physicalRelativeCumulant P ht (fun _ : Fin 1 => A) physicalMeanEndpointOrder
  have hF : Continuous F := continuous_physicalHeatCumulant_of_operator_bound P ht hM _
    (fun _ => hA) (fun _ => hB)
  have hG : Continuous G := hF.sub (continuous_const.mul (wilsonFullHeatDiagonal_continuous ht))
  have hGS (a : UnitTorus) (x : Fin 1 × Bool → UnitTorus) : G (fun i => a+x i) = G x := by
    dsimp only [G]
    change F ((a+·) ∘ x)-j*wilsonFullHeatDiagonal t (fun i => a+x i) = F x-j*wilsonFullHeatDiagonal t x
    rw [hS]
    exact congrArg (fun y => F x-j*y) (wilsonFullHeatDiagonal_stationary t a x)
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hDom : ∀ᵐ ω ∂P, ∀ z, ‖physicalHeatSmoothedKernel ht (A ω) z‖ ≤ C*M :=
    .of_forall fun ω z => (hKer _ _).trans (mul_le_mul_of_nonneg_left (hB ω) hC)
  have hj : (∫ z,Z z) = j := by
    simp only [Z,physicalRelativeCumulant_mean_eq_expectedHeatKernel]
    let E := MeasurableEquiv.funUnique (Fin 1) UnitTorus
    have hE : MeasurePreserving E volume volume :=
      measurePreserving_funUnique (volume : Measure UnitTorus) (Fin 1)
    have h := hE.integral_comp' (fun y => ∫ ω,physicalHeatSmoothedKernel ht (A ω) (0,y) ∂P)
    exact h.trans (integral_expectedHeatKernel_anchor_eq_zeroMode P ht A hA hDom hS')
  have hEq : (fun z : Fin 1 → UnitTorus => G (Fin.cons 0 z ∘ physicalMeanEndpointOrder)) =
      removeCumulantDiagonal t Z := by
    funext z
    change Z z-j*wilsonFullHeatDiagonal t (Fin.cons 0 z ∘ physicalMeanEndpointOrder) =
      Z z-(∫ x,Z x)*(compactDiagonalProfile4 1 t z:ℝ)
    rw [hj,wilsonFullHeatDiagonal_relative_eq]
  have h := endpointMarkedNorm_eq_scaledCumulantNorm hr 1 G physicalMeanEndpointOrder hG hGS
  change markedAritySpatialScale r 1*endpointAnchoredNorm r 8 G = _ at h
  have hScale : markedAritySpatialScale r 1 = 1 := by rw [markedAritySpatialScale_eq hr]; norm_num
  rw [hScale,one_mul,hEq] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem physicalMixedBinaryDaughter_markedMean_sub_diagonal_norm {Ω J : Type}
    [MeasurableSpace Ω] [Fintype J] (P : Measure Ω) [IsProbabilityMeasure P]
    {t r M : ℝ} (ht : 0 < t) (hr : 0 < r) (hM : 0 ≤ M)
    (U : J → Ω → UnitTorusOperator) (A : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ ω, ‖A ω‖ ≤ M)
    (o : Bool) (hCard : Fintype.card J = 0) :
    let C := physicalHeatCumulant P ht (fun _ : Fin 1 => A)
    let F := physicalMixedBinaryDaughter P ht U A o
    let e := torusOperatorMode 1 (0:Grid 4)
    let j := ∫ ω,kernelPair (A ω) e e ∂P
    (∀ a x, C ((a+·) ∘ x) = C x) →
    (∀ a (z : UnitTorus × UnitTorus),
      (∫ ω,physicalHeatSmoothedKernel ht (A ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P) →
    endpointAnchoredNorm r 8 (fun x => F x-j*wilsonFullHeatDiagonal t x) =
      ENNReal.ofReal (scaledCumulantNorm 0 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 1 => A) physicalMeanEndpointOrder))) := by
  intro C F e j hS hS'
  let U₀ := Option (Option (J × Bool))
  let D := binaryDaughterEndpointEquiv (J := J) o
  let f : Option J ≃ Fin 1 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_option,hCard]))
  let E := (f.prodCongr (Equiv.refl Bool)).symm.trans D
  have hSlot : physicalMixedBinarySlots U A = fun _ : Option J => A := by
    funext k
    cases k with
    | none => rfl
    | some k =>
      letI : IsEmpty J := Fintype.card_eq_zero_iff.mp hCard
      exact isEmptyElim k
  have hF (x : U₀ → UnitTorus) : F x = C (x ∘ E) := by
    change physicalHeatCumulant P ht (physicalMixedBinarySlots U A) (x ∘ D) = C (x ∘ E)
    rw [hSlot]
    have h := physicalHeatCumulant_slot_reindex P ht A f (x ∘ E)
    have hX : (x ∘ E) ∘ f.prodCongr (Equiv.refl Bool) = x ∘ D := by
      funext k
      simp only [E,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    rwa [hX] at h
  have hD (x : U₀ → UnitTorus) : wilsonFullHeatDiagonal t (x ∘ E) = wilsonFullHeatDiagonal t x := by
    unfold wilsonFullHeatDiagonal
    congr 1
    funext a
    exact E.prod_comp (fun j => (compactTorusHeat4 1 t (x j-a):ℂ))
  let R (x : Fin 1 × Bool → UnitTorus) := C x-j*wilsonFullHeatDiagonal t x
  have hR : Measurable R := (measurable_physicalHeatCumulant P ht _ (fun _ => hA)).sub
    ((wilsonFullHeatDiagonal_continuous ht).measurable.const_mul j)
  have hRS (a : UnitTorus) (x : Fin 1 × Bool → UnitTorus) : R ((a+·) ∘ x) = R x := by
    unfold R
    rw [hS]
    exact congrArg (fun y => C x-j*y) (wilsonFullHeatDiagonal_stationary t a x)
  have hEq : (fun x => F x-j*wilsonFullHeatDiagonal t x) = fun x => R (x ∘ E) := by
    funext x
    rw [hF,← hD x]
  have hReindex : endpointAnchoredNorm r 8 (fun x => R (x ∘ E)) = endpointAnchoredNorm r 8 R := by
    simpa only [Equiv.symm_symm] using endpointAnchoredNorm_reindex (none : U₀) E.symm r 8 R hR hRS
  rw [hEq,hReindex]
  exact physicalMarkedMean_diagonal_sub_anchoredNorm_eq P ht hr hM A hA hB hS hS'

end FixedMass

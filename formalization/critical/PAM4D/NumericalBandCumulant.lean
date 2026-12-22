import PAM4D.TestedStationaryCumulant
import PAM4D.WilsonSectorFourierCumulant

/-! Finite physical bands and cancellation of the Haar volume in tested cumulants. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

private theorem stationaryBandConfigurations_card {I : Type*} [Fintype I] (e : I) (S : Finset (Grid 4)) :
    ((Finset.univ : Finset (I → ↥S)).filter (fun k => ∑ i, (k i : Grid 4) = 0)).card ≤
      S.card^(Fintype.card I-1) := by
  let U := (Finset.univ : Finset (I → ↥S)).filter (fun k => ∑ i, (k i : Grid 4) = 0)
  let f (k : ↥U) (i : OtherEndpoint e) : ↥S := k.1 i.1
  have hInj : Injective f := by
    intro p q hpq
    apply Subtype.ext
    have hOther (i : I) (hi : i ≠ e) : p.1 i = q.1 i := congrFun hpq ⟨i,hi⟩
    have hSum : (∑ i ∈ (Finset.univ : Finset I).erase e, (p.1 i : Grid 4)) =
        ∑ i ∈ (Finset.univ : Finset I).erase e, (q.1 i : Grid 4) :=
      sum_congr rfl fun i hi => congrArg Subtype.val (hOther i (mem_erase.mp hi).1)
    have hP := (mem_filter.mp p.2).2
    have hQ := (mem_filter.mp q.2).2
    rw [← sum_erase_add _ _ (Finset.mem_univ e),hSum] at hP
    rw [← sum_erase_add _ _ (Finset.mem_univ e)] at hQ
    have hAt : p.1 e = q.1 e := Subtype.ext (add_left_cancel (hP.trans hQ.symm))
    funext i
    by_cases hi : i = e
    · simpa only [hi] using hAt
    · exact hOther i hi
  have hCard : Fintype.card (OtherEndpoint e) = Fintype.card I-1 := by
    have hEq := Fintype.card_congr (Equiv.optionSubtypeNe e)
    rw [Fintype.card_option] at hEq
    rw [← hEq]
    exact (Nat.add_sub_cancel _ _).symm
  have h := Fintype.card_le_of_injective f hInj
  simpa only [Fintype.card_coe,Fintype.card_fun,hCard] using h

/-- A physical Fourier expansion has an additional `L⁻⁴` per operator mode.
Combining it with the Haar mass in a stationary joint cumulant leaves one
normalized cardinality for each free endpoint. -/
theorem stationaryOperatorBand_sum_le {I : Type*} [Fintype I] (e : I)
    (S : Finset (Grid 4)) {L : ℝ} (hL : 0 < L) (r : ℕ) (hDim : Fintype.card I = 2*r)
    (Q w : (I → ↥S) → ℂ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hZero : ∀ k, (∑ i, (k i : Grid 4)) ≠ 0 → Q k = 0)
    (hQ : ∀ k, ‖Q k‖ ≤ L⁻¹^(4*(r-1))*A) (hw : ∀ k, ‖w k‖ ≤ C) :
    ‖((L⁻¹^(4*r):ℝ):ℂ)*∑ k, w k*Q k‖ ≤ (L⁻¹^4*(S.card:ℝ))^(2*r-1)*(C*A) := by
  let U := (Finset.univ : Finset (I → ↥S)).filter (fun k => ∑ i, (k i : Grid 4) = 0)
  have hU : (∑ k ∈ U, w k*Q k) = ∑ k, w k*Q k := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hk' : (∑ i, (k i : Grid 4)) ≠ 0 := by
      simpa only [U,Finset.mem_filter,Finset.mem_univ,true_and] using hk
    rw [hZero k hk',mul_zero]
  have hCard : (U.card:ℝ) ≤ (S.card:ℝ)^(2*r-1) := by
    rw [← Nat.cast_pow]
    exact_mod_cast (stationaryBandConfigurations_card e S).trans_eq (by rw [hDim])
  have hSum : ‖∑ k, w k*Q k‖ ≤ (S.card:ℝ)^(2*r-1)*(C*(L⁻¹^(4*(r-1))*A)) := by
    rw [← hU]
    calc
      _ ≤ ∑ k ∈ U, ‖w k*Q k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ U, C*(L⁻¹^(4*(r-1))*A) := sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (hw k) (hQ k) (norm_nonneg _) hC
      _ = (U.card:ℝ)*(C*(L⁻¹^(4*(r-1))*A)) := by simp only [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  have hR : 0 < r := by
    letI : Nonempty I := ⟨e⟩
    have := Fintype.card_pos (α := I)
    omega
  have hPow : L⁻¹^(4*r)*L⁻¹^(4*(r-1)) = (L⁻¹^4)^(2*r-1) := by
    rw [← pow_add,← pow_mul]
    congr 1
    omega
  rw [mul_pow,← hPow]
  ring

section Observations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ}

def numericalBandObservation (L : ℝ) (S : Finset (Grid 4))
    (w : ↥S × ↥S → ℂ) (Q : (↥S × ↥S) → Ω → ℂ) (ω : Ω) : ℂ :=
  ((L⁻¹^4 : ℝ):ℂ)*∑ i, w i*Q i ω

set_option maxHeartbeats 420000 in
theorem numericalBandObservation_cumulant_le (hr : 0 < r) (S : Finset (Grid 4))
    (hS : S.Nonempty) {L : ℝ} (hL : 0 < L)
    (w : Fin r → (↥S × ↥S) → ℂ) (Q : Fin r → (↥S × ↥S) → Ω → ℂ)
    (hI : ∀ a : Fin r → ↥S × ↥S, ∀ (p : Setoid (Fin r)) (b : Quotient p),
      Integrable (fun ω => ∏ i : UVDependentBlock p b, Q i.1 (a i.1) ω) P)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : ∀ i j, ‖w i j‖ ≤ C)
    (hZero : ∀ a : Fin r → ↥S × ↥S, (∑ i, (((a i).1 : Grid 4)+((a i).2 : Grid 4))) ≠ 0 →
      uvOrderedCumulant P (fun i => Q i (a i)) = 0)
    (hQ : ∀ a : Fin r → ↥S × ↥S, ‖uvOrderedCumulant P (fun i => Q i (a i))‖ ≤ L⁻¹^(4*(r-1))*A) :
    ‖uvOrderedCumulant P (fun i => numericalBandObservation L S (w i) (Q i))‖ ≤
      (L⁻¹^4*(S.card:ℝ))^(2*r-1)*(C^r*A) := by
  letI : DecidableEq (Fin r) := Classical.decEq _
  letI : DecidableEq (Fin r × Bool) := Classical.decEq _
  letI : Inhabited ↥S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let J := ↥S × ↥S
  let c : ℂ := ((L⁻¹^4:ℝ):ℂ)
  let X (i : Fin r) (j : J) (ω : Ω) := w i j*Q i j ω
  have hX (a : Fin r → J) (p : Setoid (Fin r)) (b : Quotient p) :
      Integrable (fun ω => ∏ i : UVDependentBlock p b, X i.1 (a i.1) ω) P := by
    apply ((hI a p b).const_mul (∏ i : UVDependentBlock p b, w i.1 (a i.1))).congr
    exact .of_forall fun ω => (prod_mul_distrib (f := fun i : UVDependentBlock p b => w i.1 (a i.1))
      (g := fun i => Q i.1 (a i.1) ω)).symm
  change ‖uvOrderedCumulant P (fun i ω => c*(∑ j, X i j ω))‖ ≤ _
  rw [uvOrderedCumulant_mul_slots,prod_const,card_univ,Fintype.card_fin]
  have hExpand : uvOrderedCumulant P (fun i ω => ∑ j : J, X i j ω) =
      ∑ a : Fin r → J, uvOrderedCumulant P (fun i => X i (a i)) :=
    uvOrderedCumulant_sum_choices (J := fun _ => J) X hX
  rw [hExpand]
  have hCumulant (a : Fin r → J) : uvOrderedCumulant P (fun i => X i (a i)) =
      (∏ i, w i (a i))*uvOrderedCumulant P (fun i => Q i (a i)) :=
    uvOrderedCumulant_mul_slots (fun i => w i (a i)) (fun i => Q i (a i))
  simp_rw [hCumulant]
  let e : (Fin r × Bool → ↥S) ≃ (Fin r → J) :=
    { toFun := fun k i => (k (i,false),k (i,true))
      invFun := fun a k => if k.2 then (a k.1).2 else (a k.1).1
      left_inv := fun k => funext fun ⟨i,b⟩ => by cases b <;> rfl
      right_inv := fun k => funext fun i => rfl }
  let V (k : Fin r × Bool → ↥S) := uvOrderedCumulant P (fun i => Q i (e k i))
  let W (k : Fin r × Bool → ↥S) := ∏ i, w i (e k i)
  have hSum : (∑ k, W k*V k) = ∑ a : Fin r → J, (∏ i, w i (a i))*uvOrderedCumulant P (fun i => Q i (a i)) :=
    e.sum_comp (fun a => (∏ i, w i (a i))*uvOrderedCumulant P (fun i => Q i (a i)))
  erw [← hSum]
  have hc : c^r = ((L⁻¹^(4*r):ℝ):ℂ) := by dsimp only [c]; rw [← Complex.ofReal_pow,pow_mul]
  rw [hc]
  have hMom (k : Fin r × Bool → ↥S) (hk : (∑ i, (k i : Grid 4)) ≠ 0) : V k = 0 := by
    apply hZero
    simpa only [Fintype.sum_prod_type,Fintype.sum_bool, e,Equiv.coe_fn_mk,add_comm] using hk
  refine stationaryOperatorBand_sum_le (⟨0,hr⟩,false) S hL r (by simp [Nat.mul_comm]) V W (C := C^r) hA (by positivity)
    hMom (fun k => hQ (e k)) fun k => ?_
  rw [show W k = ∏ i, w i (e k i) from rfl,norm_prod]
  calc
    _ ≤ ∏ _i : Fin r, C := prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hw i (e k i))
    _ = _ := by simp

end Observations

end PAM4D

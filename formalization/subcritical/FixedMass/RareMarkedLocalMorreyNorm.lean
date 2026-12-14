import FixedMass.RareMarkedCellTail
import FixedMass.RareMarkedL1Morrey
import FixedMass.RareMarkedMorreyRemainder

/-! A later screening multiplier has a small local L² action once
its support has a fixed cell cover and the inverse image obeys Morrey
bounds. Tightness permits taking the exhaustion after the inner limit. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem rareL2_mul_norm_le_of_local_cells {N : ℕ}
    (E : Set (Coordinates 4)) (hE : MeasurableSet E)
    (Q : Fin N → Set (Coordinates 4)) (hQ : ∀ i, MeasurableSet (Q i))
    (u v : EuclideanRealL2) (B : Coordinates 4 → ℝ) {A d τ : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hBound : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖B x‖ ≤ A)
    (hv : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), v x = B x*u x)
    (hCover : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∈ E → B x ≠ 0 → ∃ j, x ∈ Q j)
    (hLocal : ∀ j, (∫ x in Q j, (u x)^2) ≤ d^2)
    (hTail : (∫ x in Eᶜ, (u x)^2) ≤ τ^2) :
    ‖v‖ ≤ A*(Real.sqrt N*d+τ) := by
  let g (x : Coordinates 4) := (u x)^2
  let f (x : Coordinates 4) := Eᶜ.indicator g x + ∑ j : Fin N, (Q j).indicator g x
  have hg : Integrable g := rareEuclideanL2_integrable_sq u
  have hf : Integrable f := (hg.indicator hE.compl).add
    (integrable_finset_sum _ fun j _ ↦ hg.indicator (hQ j))
  have hf₀ (x : Coordinates 4) : 0 ≤ f x :=
    add_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
  have hDom : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), (v x)^2 ≤ A^2*f x := by
    filter_upwards [hv,hBound,hCover] with x hVx hBx hCx
    by_cases h : B x = 0
    · rw [hVx,h,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (hf₀ x)
    have hG : g x ≤ f x := by
      by_cases hx : x ∈ E
      · obtain ⟨j,hj⟩ := hCx hx h
        have hOne : (Q j).indicator g x ≤ ∑ i : Fin N, (Q i).indicator g x :=
          Finset.single_le_sum (f := fun i : Fin N ↦ (Q i).indicator g x)
          (fun i _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (Finset.mem_univ j)
        rw [indicator_of_mem hj] at hOne
        exact hOne.trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
      · unfold f
        rw [indicator_of_mem (show x ∈ Eᶜ from hx)]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    have hB₂ := pow_le_pow_left₀ (norm_nonneg _) hBx 2
    rw [Real.norm_eq_abs,sq_abs] at hB₂
    rw [hVx,mul_pow]
    exact (mul_le_mul_of_nonneg_right hB₂ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hG (sq_nonneg _))
  have hfBound : (∫ x, f x) ≤ (N:ℝ)*d^2+τ^2 := by
    unfold f
    rw [integral_add (hg.indicator hE.compl) (integrable_finset_sum _ fun j _ ↦ hg.indicator (hQ j)),
      integral_indicator hE.compl,integral_finset_sum _ (fun j _ ↦ hg.indicator (hQ j))]
    have hSum : (∑ j : Fin N, ∫ x, (Q j).indicator g x) ≤ (N:ℝ)*d^2 := by
      calc
        _ ≤ ∑ _ : Fin N, d^2 := Finset.sum_le_sum fun j _ ↦ by
          rw [integral_indicator (hQ j)]
          exact hLocal j
        _ = _ := by simp
    exact (add_le_add hTail hSum).trans_eq (add_comm _ _)
  have hNormSq : ‖v‖^2 ≤ A^2*((N:ℝ)*d^2+τ^2) := by
    rw [realL2_norm_sq_eq_integral]
    exact ((integral_mono_ae (rareEuclideanL2_integrable_sq v) (hf.const_mul (A^2)) hDom).trans_eq
      (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hfBound (sq_nonneg _))
  have hprod : 0 ≤ Real.sqrt N*d := mul_nonneg (Real.sqrt_nonneg _) hd
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (add_nonneg hprod hτ))).mp
  calc
    _ ≤ A^2*((N:ℝ)*d^2+τ^2) := hNormSq
    _ ≤ (A*(Real.sqrt N*d+τ))^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hN : (N:ℝ)*d^2 = (Real.sqrt N*d)^2 := by
        rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
      rw [hN]
      nlinarith only [mul_nonneg hprod hτ]

set_option maxHeartbeats 1300000 in
theorem eventually_rareLaterAddition_morrey_norm_le {ι : Type*} {l : Filter ι} {N : ℕ}
    (B : ι → Coordinates 4 → ℝ) (u v : ι → EuclideanRealL2)
    {η A ω D H : ℝ} (hη : 0 < η) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hBound : ∀ᶠ n in l, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖B n x‖ ≤ H/(η^2))
    (hProduct : ∀ᶠ n in l, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), v n x = B n x*u n x)
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in l, (∫ x in (closedBall 0 M)ᶜ, (u n x)^2) ≤ ε^2)
    (hCover : ∀ M : ℝ, ∀ᶠ n in l, ∃ q : Fin N → Coordinates 4,
      ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∈ closedBall 0 M → B n x ≠ 0 →
        ∃ j, x ∈ closedBall (q j) (A*η))
    (hMorrey : ∀ᶠ n in l, ∀ x : Coordinates 4,
      (∫ y in closedBall x (A*η), (u n y)^2) ≤ (D*η^ω)^2) :
    ∀ ε > 0, ∀ᶠ n in l, ‖v n‖ ≤ (H*Real.sqrt N*D)*η^(ω-2)+ε := by
  intro ε hε
  let C := H/η^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let τ := ε/(C+1)
  have hτ : 0 < τ := div_pos hε (by positivity)
  obtain ⟨M,hTail⟩ := hTight τ hτ
  filter_upwards [hBound,hProduct,hTail,hCover M,hMorrey] with n hnB hnP hnT hnC hnM
  obtain ⟨q,hq⟩ := hnC
  have hd : 0 ≤ D*η^ω := mul_nonneg hD (Real.rpow_nonneg hη.le _)
  have h := rareL2_mul_norm_le_of_local_cells (closedBall 0 M) isClosed_closedBall.measurableSet
    (fun j ↦ closedBall (q j) (A*η)) (fun _ ↦ isClosed_closedBall.measurableSet) (u n) (v n) (B n)
    hC hd hτ.le hnB hnP hq (fun j ↦ hnM (q j)) hnT
  have hE : C*τ ≤ ε := by
    rw [show C*τ = (C*ε)/(C+1) by simp only [τ]; rw [mul_div_assoc]]
    refine (div_le_iff₀ (by positivity)).2 ?_
    nlinarith only [hε.le]
  have hBase : C*(Real.sqrt N*(D*η^ω)) = (H*Real.sqrt N*D)*η^(ω-2) := by
    rw [Real.rpow_sub hη,Real.rpow_two]
    dsimp only [C]
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    congr 1
    ring
  exact h.trans (by rw [mul_add,hBase]; exact add_le_add_left hE _)

theorem eventually_rare_scaled_later_addition_morrey_norm_le {ι H : Type*}
    {l : Filter ι} [NormedAddCommGroup H] (v : ℕ → ι → H) (j : ℕ)
    {a b ω C : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 < b) (hω : ω < 2) (hC : 0 ≤ C)
    (hLocal : ∀ i < j, ∀ ε > 0, ∀ᶠ n in l, ‖v i n‖ ≤ C*(b*a^i)^(ω-2)+ε) :
    ∀ ε > 0, ∀ᶠ n in l,
      (b*a^j)^2*‖∑ i ∈ Finset.range j, v i n‖ ≤ (C/(1-a^(2-ω)))*(b*a^j)^ω+ε := by
  intro ε hε
  let η (i : ℕ) := b*a^i
  have hη (i : ℕ) : 0 < η i := mul_pos hb (pow_pos ha₀ _)
  let p := 1-a^(2-ω)
  have hp : 0 < p := sub_pos.mpr (Real.rpow_lt_one ha₀.le ha₁ (sub_pos.mpr hω))
  let K := (η j)^ω/p
  have hK : 0 ≤ K := div_nonneg (Real.rpow_nonneg (hη j).le _) hp.le
  let d := ε/(K+1)
  have hd : 0 < d := div_pos hε (by positivity)
  have hEach (i : Fin j) : ∀ᶠ n in l, ‖v i n‖ ≤ (C+d)*(η i)^(ω-2) := by
    have hPos : 0 < (η i)^ (ω-2) := Real.rpow_pos_of_pos (hη i) _
    have h := hLocal i i.isLt (d*(η i)^(ω-2)) (mul_pos hd hPos)
    simpa only [add_mul] using h
  have hAll := eventually_all.2 hEach
  filter_upwards [hAll] with n hn
  have h := rare_scaled_later_addition_morrey_error (fun i ↦ v i n) j ha₀ ha₁ hb hω
    (add_nonneg hC hd.le) (fun i hi ↦ hn ⟨i,hi⟩)
  have hDK : d*K ≤ ε := by
    rw [show d*K = (K*ε)/(K+1) by simp only [d]; rw [mul_comm,mul_div_assoc]]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hε.le])
  have hForm : ((C+d)/p)*(η j)^ω = (C/p)*(η j)^ω+d*K := by
    dsimp only [K]
    rw [add_div,add_mul,div_mul_eq_mul_div,← mul_div_assoc]
    ring
  change (η j)^2*‖∑ i ∈ Finset.range j, v i n‖ ≤ (C/p)*(η j)^ω+ε
  exact h.trans (hForm.le.trans (add_le_add_left hDK _))

end FixedMass

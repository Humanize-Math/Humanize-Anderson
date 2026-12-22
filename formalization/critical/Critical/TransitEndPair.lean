import Critical.TransitEndRates

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


variable {β : ℝ} {q : Plan β} {m : Method q.setup} {H N t T Y : ℝ}
    {J : ℕ} {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {F G : Z → ℕ → C(UnitTorus,ℝ)} {k : ℕ} {Φ : Operator} {u v : Z → UnitTorusL2}

def endPair (M t : ℝ) (Φ : Operator) (F G : Z → ℕ → C(UnitTorus,ℝ)) (k : ℕ)
    (u v : Z → UnitTorusL2) (z : Z) :=
  (⟪u z,(Screen.correction M t Φ (Screen.multiplication (F z k)) -
    Screen.correction M t Φ (Screen.multiplication (G z k))) (v z)⟫_ℂ).re

theorem EndPrices.early (h : m.EndPrices J H N)
    (hn : 0 < N) (ht : 0 < t) (hy : 0 ≤ Y) (hp : ‖Φ‖ ≤ 1)
    (hu : ∀ z, ‖u z‖ ≤ T/(5*q.setup.δ)) (hv : ∀ z, ‖v z‖ ≤ T/(5*q.setup.δ))
    (hf : ∀ z x, |F z k x - G z k x| ≤ t*Real.exp (m.uniformRate switch_exists.choose*N)*Y)
    {E : Set Z} (he : μ.real E ≤ Real.exp (-m.badRate*N))
    (hg : ∀ z ∉ E,
      (∀ x, |F z k x - G z k x| ≤ t*N^(Ladder.price (2*J))*Y) ∧
      charge (F z) (G z) k (Φ (u z)) ≤ Ladder.leakage N (2*(J+1))/4 * (T/(5*q.setup.δ))^2 ∧
      charge (F z) (G z) k (Φ (v z)) ≤ Ladder.leakage N (2*(J+1))/4 * (T/(5*q.setup.δ))^2) :
    EndBill μ (endPair q.setup.M t Φ F G k u v) (T^2*(1/N^3)*Y) := by
  let d := 5*q.setup.δ
  let r := Ladder.leakage N (2*(J+1))/4 * (T/d)^2
  let a := N^(Ladder.price (2*J))*Y
  let b := Real.exp (m.uniformRate switch_exists.choose*N)*Y
  have hm := q.setup.nonneg
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hr : 0 ≤ r := by unfold r Ladder.leakage; positivity
  refine (EndBill.split he (a := q.setup.M*a*(r+r))
    (b := q.setup.M*b*((T/d)^2+(T/d)^2)) (by positivity) (by positivity) ?_ ?_).mono ?_
  · intro z hz
    obtain ⟨hl,hu',hv'⟩ := hg z hz
    refine (insert_pair_charge (F z) (G z) k Φ (u z) (v z) ht hm (Y := a) ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by positivity))
    intro x
    unfold a
    rw [← mul_assoc]
    exact hl x
  · intro z
    have hc (w : UnitTorusL2) (hw : ‖w‖ ≤ T/d) : charge (F z) (G z) k (Φ w) ≤ (T/d)^2 :=
      (charge_le _ _ _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
        ((Φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hw)) 2)
    refine (insert_pair_charge (F z) (G z) k Φ (u z) (v z) ht hm (Y := b) ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hc _ (hu z)) (hc _ (hv z))) (by positivity))
    intro x
    unfold b
    rw [← mul_assoc]
    exact hf z x
  · have hh := add_le_add h.sparse h.rare
    rw [add_halves] at hh
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (sq_nonneg T)) hy)
    unfold a b r d
    ring


/-- The mask increments have exponentially small second moments.
Near the terminal radius the fourth moment of the smoothed tests
admits a pointwise upper bound on the whole probability space. -/
theorem EndPrices.late (h : m.EndPrices J H N)
    (hn : 0 < N) (ht : 0 < t) (hT : 0 < T) (hy : 0 < Y) (hh : 0 < H)
    (hi : Integrable (fun z => maskEnergy (F z k) (G z k)) μ)
    (he : (∫ z, maskEnergy (F z k) (G z k) ∂μ) ≤
      (t*(N^(Ladder.price (2*J))*Real.exp (-(β/4)*N))*Y)^2)
    (hu : ∀ z, fourth (Φ (u z)) ≤ (T^2*H)^2)
    (hv : ∀ z, fourth (Φ (v z)) ≤ (T^2*H)^2)
    (hi' : ∀ f, Integrable (fun x => ‖Φ f x‖^4) ν₀) :
    EndBill μ (endPair q.setup.M t Φ F G k u v) (T^2*(1/N^3)*Y) := by
  let D := t*(N^(Ladder.price (2*J))*Real.exp (-(β/4)*N))*Y
  let A := T^2*H
  let f (z : Z) := maskEnergy (F z k) (G z k)
  have hd : 0 < D := by unfold D; positivity
  have ha : 0 < A := by unfold A; positivity
  have hm := q.setup.nonneg
  have hl : Integrable (fun z => A/D*f z) μ := hi.const_mul (A/D)
  have hr : Integrable (fun _ : Z => D/A*(A^2 + A^2)) μ := integrable_const _
  refine ⟨_,(hl.add hr).const_mul |q.setup.M/t|,.of_forall ?_,?_⟩
  · intro z
    exact (insert_pair_bound q.setup.M t Φ _ _ (u z) (v z) (hi' _) (hi' _) hd ha).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add (hu z) (hv z)) (by positivity))) (abs_nonneg _))
  rw [integral_const_mul,integral_add' hl hr,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul,abs_of_nonneg (div_nonneg hm ht.le)]
  calc
    _ ≤ q.setup.M/t * (A/D*D^2 + D/A*(A^2+A^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl) (by positivity)
    _ = q.setup.M/t * (3*D*A) := by field_simp; ring
    _ = T^2*(3*q.setup.M*(N^(Ladder.price (2*J))*Real.exp (-(β/4)*N))*H)*Y := by
      unfold D A
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.top (sq_nonneg _)) hy.le

end Critical.Shield.Method


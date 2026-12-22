import Critical.JointActivity

/-! Finite feedback on active cells. The relation points towards
earlier active cells at comparable scales. The contribution from
all other cells is measured relative to a bound on the whole array. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

namespace Ladder
variable {X : Type*}

def chain (R : X → X → Prop) : ℕ → X → Prop
  | 0, _ => True
  | k+1, x => ∃ y, R x y ∧ chain R k y

def power (K : ℕ) := 3*(K+1)
def price (K : ℕ) : ℝ := ((power K+1:ℕ):ℝ)
def leakage (S : ℝ) (K : ℕ) := (2*S^(power K))⁻¹

theorem bound {R : X → X → Prop} {g : X → ℝ} {S h : ℝ} {K : ℕ}
    (hs : 2 ≤ S) (hh : 0 ≤ h)
    (hb : BddAbove (Set.range g)) (hn : ∀ x, 0 ≤ g x)
    (hc : ∀ x, ¬ chain R (K+1) x)
    (step : ∀ (x : X) (Y M : ℝ), 0 ≤ Y → 0 ≤ M → (∀ y, R x y → g y ≤ Y) →
      (∀ y, g y ≤ M) → g x ≤ S^2*(h + Y + leakage S K * M))
    (x : X) : g x ≤ S^(price K)*h := by
  let M := sSup (Set.range g)
  have hM (y : X) : g y ≤ M := le_csSup hb (Set.mem_range_self y)
  have h₀ := (hn x).trans (hM x)
  have hp : 0 < S := by linarith only [hs]
  have h₁ : 1 ≤ S := by linarith only [hs]
  let C := h + leakage S K*M
  have hC : 0 ≤ C := by unfold C leakage; positivity
  have hstep (n : ℕ) (u : X) (hu : ¬ chain R (n+1) u) : g u ≤ S^(power n)*C := by
    induction n generalizing u with
    | zero =>
      have he (v : X) (hv : R u v) : g v ≤ 0 := (hu ⟨v,hv,trivial⟩).elim
      refine (step u 0 M le_rfl h₀ he hM).trans ?_
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide : 2 ≤ power 0)) hC
    | succ n ih =>
      have he (v : X) (hv : R u v) : g v ≤ S^(power n)*C :=
        ih v (fun hv' => hu ⟨v,hv,hv'⟩)
      refine (step u (S^(power n)*C) M (by positivity) h₀ he hM).trans ?_
      have ht := le_mul_of_one_le_left hC (one_le_pow₀ (n := power n) h₁)
      rw [show power (n+1) = power n + 3 by unfold power; omega,pow_add]
      calc
        _ = S^2 * (C + S^(power n)*C) := by unfold C; ring
        _ ≤ S^2 * (S * (S^(power n)*C)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          linarith only [ht,mul_le_mul_of_nonneg_right hs
            (by positivity : 0 ≤ S^(power n)*C)]
        _ = _ := by ring
  have hu : M ≤ S^(power K)*C := by
    refine csSup_le ⟨g x,Set.mem_range_self x⟩ ?_
    rintro _ ⟨u,rfl⟩
    exact hstep K u (hc u)
  have he : S^(power K)*C = S^(power K)*h + M/2 := by
    unfold C leakage
    field_simp
    ring
  rw [price,Real.rpow_natCast]
  have hfinal : M ≤ 2*(S^(power K)*h) := by
    rw [he] at hu
    exact (show ∀ x y : ℝ, x ≤ y+x/2 → x ≤ 2*y by intros; linarith) _ _ hu
  exact ((hM x).trans hfinal).trans ((mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ S^(power K)*h)).trans_eq (by rw [pow_succ]; ring))
end Ladder

abbrev Address := ℕ × UnitTorus

variable {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

def close (n L : ℝ) (x y : Address) : Prop :=
  y.1 < x.1 ∧ r.t (x.1+1) ≤ L*r.t (y.1+1) ∧
    dist y.2 x.2 ≤ (m.C*n + 2)*Real.sqrt (r.t (x.1+1))

def activeUnion (F G : ℕ → C(UnitTorus,ℝ)) (l : ℕ) : Set UnitTorus :=
  {y | F l y ≠ 0 ∨ G l y ≠ 0}

def edge (n L : ℝ) (F G : ℕ → C(UnitTorus,ℝ)) (x y : Address) : Prop :=
  x.1 < r.k ∧ x.2 ∈ activeUnion F G x.1 ∧ m.close r n L x y ∧ y.2 ∈ activeUnion F G y.1

def rowSize (F G : ℕ → C(UnitTorus,ℝ)) (x : Address) :=
  if x.1 < r.k then |F x.1 x.2-G x.1 x.2| / r.t (x.1+1) else 0

theorem row_ceiling (F G : ℕ → C(UnitTorus,ℝ)) :
    BddAbove (Set.range (rowSize r F G)) := by
  let e (k : ℕ) := (‖F k‖+‖G k‖)/r.t (k+1)
  have h₀ (k : ℕ) : 0 ≤ e k := div_nonneg (by positivity) (r.pos _).le
  refine ⟨∑ k ∈ Finset.range r.k, e k,?_⟩
  rintro _ ⟨x,rfl⟩
  unfold rowSize
  split
  next hx =>
    refine le_trans ?_ (Finset.single_le_sum (f := e) (fun k _ => h₀ k)
      (Finset.mem_range.mpr hx))
    apply div_le_div_of_nonneg_right _ (r.pos _).le
    exact (abs_sub _ _).trans (add_le_add ((F _).norm_coe_le_norm _)
      ((G _).norm_coe_le_norm _))
  next => exact Finset.sum_nonneg fun k _ => h₀ k

end Critical.Shield.Method




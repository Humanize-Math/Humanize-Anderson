import FixedMass.RareEuclideanHeat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform exponential decay of the L² tails yields an integrable
exponential weight with a smaller exponent. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem rareL2_exp_weight_integrable_of_tail (u : EuclideanRealL2) {B β γ : ℝ}
    (hB : 0 ≤ B) (hβ : 0 ≤ β) (hγ : β < γ)
    (hTail : ∀ R : ℝ, 0 ≤ R →
      (∫ x in (closedBall (0:Coordinates 4) R)ᶜ, (u x)^2) ≤ B*Real.exp (-(2*γ*R))) :
    Integrable (fun x : Coordinates 4 ↦ (Real.exp (β*‖x‖)*u x)^2) := by
  let E (n : ℕ) := {x : Coordinates 4 | ‖x‖ ∈ Ico (n:ℝ) ((n:ℝ)+1)}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_Ico.preimage continuous_norm.measurable
  have hDisj : Pairwise (Disjoint on E) := by
    have hh {i j : ℕ} (h : i < j) : Disjoint (E i) (E j) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hx' : ‖x‖ < (i:ℝ)+1 := hx.2
      have hy' : (j:ℝ) ≤ ‖x‖ := hy.1
      have hij : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
      exact (not_lt_of_ge (hij.trans hy')) hx'
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact hh h
    · exact (hh h).symm
  have hUnion : (⋃ n, E n) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact mem_iUnion.mpr ⟨⌊‖x‖⌋₊,Nat.floor_le (norm_nonneg _),Nat.lt_floor_add_one _⟩
  let f (x : Coordinates 4) := (Real.exp (β*‖x‖)*u x)^2
  have hf : Measurable f := by
    have hW : Measurable (fun x : Coordinates 4 ↦ Real.exp (β*‖x‖)) := by fun_prop
    exact (hW.mul (Lp.stronglyMeasurable u).measurable).pow_const 2
  have hf₀ (x : Coordinates 4) : 0 ≤ f x := sq_nonneg _
  let M := ‖u‖^2+B
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) hB
  have hγ₀ : 0 < γ := hβ.trans_lt hγ
  have hCell (n : ℕ) : (∫ x in E n, (u x)^2) ≤ M*Real.exp (2*γ)*Real.exp (-(2*γ*n)) := by
    cases n with
    | zero =>
      have h := integral_mono_measure (Measure.restrict_le_self (s := E 0)) (.of_forall fun _ ↦ sq_nonneg _) 
        (rareEuclideanL2_integrable_sq u)
      rw [rareL2_integral_sq] at h
      simp only [Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
      exact h.trans ((le_add_of_nonneg_right hB).trans
        (le_mul_of_one_le_right hM (Real.one_le_exp_iff.mpr (by positivity))))
    | succ n =>
      have hsub : E (n+1) ⊆ (closedBall (0:Coordinates 4) (n:ℝ))ᶜ := by
        intro x hx hx'
        have h₁ : ((n+1:ℕ):ℝ) ≤ ‖x‖ := hx.1
        have h₂ : ‖x‖ ≤ (n:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hx'
        push_cast at h₁
        linarith only [h₁,h₂]
      have h := integral_mono_measure (Measure.restrict_mono hsub le_rfl) (.of_forall fun _ ↦ sq_nonneg _)
        (rareEuclideanL2_integrable_sq u).restrict
      refine h.trans ((hTail n (Nat.cast_nonneg _)).trans ?_)
      have he : Real.exp (2*γ)*Real.exp (-(2*γ*((n+1:ℕ):ℝ))) = Real.exp (-(2*γ*n)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_assoc M,he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le
  have hP (n : ℕ) (x : Coordinates 4) (hx : x ∈ E n) :
      f x ≤ Real.exp (2*β*((n:ℝ)+1))*(u x)^2 := by
    have hx' : ‖x‖ ≤ (n:ℝ)+1 := hx.2.le
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 2*β))
    dsimp only [f]
    rw [mul_pow,← Real.exp_nat_mul,show (2:ℕ)*(β*‖x‖) = 2*β*‖x‖ by push_cast; ring]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  let A := M*Real.exp (2*β+2*γ)
  let q := Real.exp (-(2*(γ-β)))
  have hA : 0 ≤ A := mul_nonneg hM (Real.exp_pos _).le
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by norm_num) (sub_pos.mpr hγ)))
  have hBound (n : ℕ) :
      (∫⁻ x in E n, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (A*q^n) := by
    let a := Real.exp (2*β*((n:ℝ)+1))
    have haI : IntegrableOn (fun x : Coordinates 4 ↦ a*(u x)^2) (E n) :=
      (rareEuclideanL2_integrable_sq u).restrict.const_mul a
    have hfi : IntegrableOn f (E n) := haI.mono' hf.aestronglyMeasurable
      ((ae_restrict_mem (hE n)).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (hf₀ x)]
        exact hP n x hx)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hf₀)]
    apply ENNReal.ofReal_le_ofReal
    have hh := setIntegral_mono_on hfi haI (hE n) (hP n)
    rw [integral_const_mul] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left (hCell n) (Real.exp_pos _).le).trans_eq ?_)
    dsimp only [a,A,q]
    rw [← Real.exp_nat_mul]
    have he : 2*β*((n:ℝ)+1)+2*γ+(-(2*γ*n)) = 2*β+2*γ+(n:ℝ)*(-(2*(γ-β))) := by ring
    simp only [← mul_assoc]
    -- Collect the three exponential factors before comparing their exponents.
    calc
      _ = M*(Real.exp (2*β*((n:ℝ)+1))*Real.exp (2*γ)*Real.exp (-(2*γ*n))) := by ring
      _ = M*(Real.exp (2*β+2*γ)*Real.exp ((n:ℝ)*(-(2*(γ-β))))) := by
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,he]
      _ = _ := by push_cast; ring
  refine ⟨hf.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_enorm_of_nonneg hf₀,← setLIntegral_univ,← hUnion,
    lintegral_iUnion hE hDisj]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hBound) ?_
  have hs : Summable (fun n : ℕ ↦ A*q^n) := (summable_geometric_of_lt_one hq hq').mul_left A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hA (pow_nonneg hq _)) hs]
  exact ENNReal.ofReal_lt_top

end FixedMass

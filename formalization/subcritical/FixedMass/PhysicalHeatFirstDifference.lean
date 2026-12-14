import FixedMass.PhysicalCoarsePeriodicHeatBounds
import FixedMass.Parameters
import FixedMass.SecondDifferenceFirstDifference
import PAM4D.PeriodicHeatDifference

/-! Uniform first differences of the actual periodic heat kernel follow
from the centered second difference and Gaussian bounds. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

noncomputable section
namespace FixedMass

private theorem exists_gaussian_polynomial_sup {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → (1+x)^k*Real.exp (-(x^2/(8*T))) ≤ B := by
  have hLim : Tendsto (fun x : ℝ ↦ (2:ℝ)^k*(x^k*Real.exp (-x))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,one_mul] using polynomial_exponential_budget
      (show (0:ℝ) < 1 from zero_lt_one) (k:ℝ) (2^k)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hLim.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)))
  let S := max R 1
  let B := max ((1+S)^k) (Real.exp (2*T))
  have hS₀ : 0 ≤ S := zero_le_one.trans (le_max_right _ _)
  refine ⟨B,zero_le_one.trans ((Real.one_le_exp_iff.2 (by positivity : 0 ≤ 2*T)).trans (le_max_right _ _)),?_⟩
  intro x hx
  by_cases h : x ≤ S
  · have hp : (1+x)^k ≤ (1+S)^k := pow_le_pow_left₀ (by positivity) (add_le_add_left h _) _
    have he : Real.exp (-(x^2/(8*T))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
    exact ((mul_le_mul hp he (Real.exp_nonneg _) (by positivity)).trans_eq (mul_one _)).trans
      (le_max_left _ _)
  · have hS : S ≤ x := (lt_of_not_ge h).le
    have hx₁ := (le_max_right R (1:ℝ)).trans hS
    have hRx := (le_max_left R (1:ℝ)).trans hS
    have hp : (1+x)^k ≤ (2*x)^k := pow_le_pow_left₀ (by positivity) (by linarith only [hx₁]) _
    have he : Real.exp (-(x^2/(8*T))) ≤ Real.exp (2*T)*Real.exp (-x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← neg_div]
      apply (div_le_iff₀ (show 0 < 8*T by positivity)).2
      nlinarith only [sq_nonneg (x-4*T)]
    calc
      _ ≤ (2*x)^k*(Real.exp (2*T)*Real.exp (-x)) :=
        mul_le_mul hp he (Real.exp_nonneg _) (by positivity)
      _ = Real.exp (2*T)*((2:ℝ)^k*(x^k*Real.exp (-x))) := by rw [mul_pow]; ring
      _ ≤ Real.exp (2*T)*1 := mul_le_mul_of_nonneg_left (hR x hRx).le (Real.exp_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact le_max_right _ _

set_option maxHeartbeats 850000 in
theorem exists_weighted_coarsePeriodic_heat_le {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L t : ℝ} [Fact (0 < L)] (hL : 2*Real.sqrt T ≤ L)
      (ht : t ∈ Icc τ T) (u : PAMTorus L),
      (1+‖u‖)^k*compactTorusHeat4 L t u ≤ C := by
  obtain ⟨A,hA,hHeat⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window hτ hT
  obtain ⟨B,hB,hPoly⟩ := exists_gaussian_polynomial_sup hT k
  refine ⟨A*B,by positivity,?_⟩
  intro L t _ hL ht u
  show _ ≤ A*B
  calc
    _ ≤ (1+‖u‖)^k*(A*Real.exp (-(‖u‖^2/(8*T)))) :=
      mul_le_mul_of_nonneg_left (hHeat hL ht u) (by positivity)
    _ = A*((1+‖u‖)^k*Real.exp (-(‖u‖^2/(8*T)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPoly _ (norm_nonneg _)) hA

set_option maxHeartbeats 1500000 in
theorem exists_weighted_coarsePeriodic_heat_firstDifference_le
    {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L t : ℝ} [Fact (0 < L)] (hL : 2*Real.sqrt (4*T) ≤ L)
      (ht : t ∈ Icc τ T) (u v : PAMTorus L), dist u v ≤ 1 →
      (1+‖u‖)^k*|compactTorusHeat4 L t v-compactTorusHeat4 L t u| ≤ C*dist u v := by
  obtain ⟨A,hA,hHeat⟩ := exists_weighted_coarsePeriodic_heat_le hτ hT k
  obtain ⟨B,hB,hHeat'⟩ := exists_weighted_coarsePeriodic_heat_le
    (show 0 < 4*τ by positivity) (show 0 < 4*T by positivity) k
  let M := (2:ℝ)^k*A
  let E := 320*τ⁻¹*Real.exp ((2*τ)⁻¹)*((2:ℝ)^k*B)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨4*M+E,by positivity,?_⟩
  intro L t _ hL ht u v huv
  by_cases hn : u = v
  · subst v
    simp
  let a := dist u v
  have ha : 0 < a := dist_pos.mpr hn
  have ha₁ : a ≤ 1 := huv
  let m := ⌊1/a⌋₊
  have h₁ : 1 ≤ 1/a := (one_le_div ha).mpr ha₁
  have hm : 0 < m := Nat.floor_pos.2 h₁
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hm₁ : (m:ℝ) ≤ 1/a := Nat.floor_le (by positivity)
  have hm₂ : 1/a ≤ 2*(m:ℝ) := by
    have h := Nat.lt_floor_add_one (1/a)
    have h' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith only [h,h']
  let h := v-u
  have hh : ‖h‖ = a := by rw [← dist_eq_norm,dist_comm]
  obtain ⟨q,hq,hqN⟩ := exists_coarseCenteredLift_norm_eq L h
  have hqS : squareSum q ≤ 4*a^2 := by
    unfold squareSum
    refine (Finset.sum_le_sum (g := fun _ ↦ a^2) (fun j _ ↦ ?_)).trans_eq (by simp)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [← hh,← hqN]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm q j
  let w (i : ℕ) : PAMTorus L := u+i • h
  let F (i : ℕ) : ℝ := (1+‖u‖)^k*compactTorusHeat4 L t (w i)
  have hW (i : ℕ) (hi : i ≤ m) : (1+‖u‖)^k ≤ (2:ℝ)^k*(1+‖w i‖)^k := by
    have hShift : ‖i • h‖ ≤ 1 := by
      have hNsmul : ‖i • h‖ ≤ (i:ℝ)*‖h‖ := norm_nsmul_le
      refine hNsmul.trans ?_
      rw [hh]
      have hN : (i:ℝ) ≤ (m:ℝ) := by exact_mod_cast hi
      exact (le_div_iff₀ ha).1 (hN.trans hm₁)
    have hU : ‖u‖ ≤ ‖w i‖+1 := by
      have h := (norm_sub_le (w i) (i • h)).trans (add_le_add_left hShift _)
      simpa only [w,add_sub_cancel_right] using h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hU,norm_nonneg (w i)]) _
  have hLP : 2*Real.sqrt T ≤ L :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hT] : T ≤ 4*T)) (by norm_num)).trans hL
  have hBound (i : ℕ) (hi : i ≤ m) : |F i| ≤ M := by
    have hp : 0 ≤ compactTorusHeat4 L t (w i) := periodHeat4Real_nonneg _ _ _
    rw [abs_of_nonneg (show 0 ≤ F i from mul_nonneg (by positivity) hp)]
    exact (mul_le_mul_of_nonneg_right (hW i hi) hp).trans
      ((by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hHeat hLP ht (w i)) (by positivity)) : _ ≤ M)
  have hDiff (i : ℕ) (hi : i+1 < m) : |F (i+2)-2*F (i+1)+F i| ≤ E*a^2 := by
    let p : Fin 1 → PAMTorus L := fun _ ↦ w (i+1)
    let q' : Fin 1 → Coordinates 4 := fun _ ↦ q
    have hTj : 0 < t := hτ.trans_le ht.1
    have hK := compactProductHeat4_difference hTj p q'
    have hSub : w (i+1)-h = w i := by simp only [w,add_nsmul,one_nsmul]; abel
    have hAdd : w (i+1)+h = w (i+2) := by
      rw [show i+2 = i+1+1 by omega]
      simp only [w,add_nsmul,one_nsmul,add_assoc]
    have hD₀ : |compactTorusHeat4 L t (w (i+2))-2*compactTorusHeat4 L t (w (i+1))+compactTorusHeat4 L t (w i)| ≤
        16*(20*(1/(4*t))*squareSum q*Real.exp ((1/(4*t))/2*squareSum q))*compactTorusHeat4 L (4*t) (w (i+1)) := by
      rw [show compactTorusHeat4 L t (w (i+2))-2*compactTorusHeat4 L t (w (i+1))+
        compactTorusHeat4 L t (w i) = compactTorusHeat4 L t (w i)+compactTorusHeat4 L t (w (i+2))-
          2*compactTorusHeat4 L t (w (i+1)) by ring]
      simpa only [Fintype.prod_unique,Fintype.sum_unique,p,q',hq,hSub,hAdd,pow_one] using hK
    have hKt : 1/(4*t) ≤ 1/(4*τ) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [ht.1])
    have hS : 0 ≤ squareSum q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS₁ : squareSum q ≤ 4 := hqS.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha₁ 2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by norm_num))
    have hExp : Real.exp ((1/(4*t))/2*squareSum q) ≤ Real.exp ((2*τ)⁻¹) := by
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul (div_le_div_of_nonneg_right hKt (by norm_num)) hS₁ hS (by positivity)).trans_eq ?_
      field_simp [hτ.ne'] <;> ring
    have hD₁ : 16*(20*(1/(4*t))*squareSum q*Real.exp ((1/(4*t))/2*squareSum q)) ≤
        320*τ⁻¹*Real.exp ((2*τ)⁻¹)*a^2 := by
      have h := mul_le_mul (mul_le_mul hKt hqS hS (by positivity)) hExp (Real.exp_nonneg _) (by positivity)
      calc
        _ = 320*((1/(4*t))*squareSum q*Real.exp ((1/(4*t))/2*squareSum q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 320)
        _ = _ := by field_simp [hτ.ne'] <;> ring
    have hp : 0 ≤ compactTorusHeat4 L (4*t) (w (i+1)) := periodHeat4Real_nonneg _ _ _
    have hw := (mul_le_mul_of_nonneg_right (hW (i+1) hi.le) hp).trans
      (show ((2:ℝ)^k*(1+‖w (i+1)‖)^k)*compactTorusHeat4 L (4*t) (w (i+1)) ≤ (2:ℝ)^k*B by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hHeat' hL ⟨by linarith only [ht.1],by linarith only [ht.2]⟩ _) (by positivity))
    have hFactor : F (i+2)-2*F (i+1)+F i =
        (1+‖u‖)^k*(compactTorusHeat4 L t (w (i+2))-2*compactTorusHeat4 L t (w (i+1))+compactTorusHeat4 L t (w i)) := by
      dsimp only [F]; ring
    rw [hFactor,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+‖u‖)^k)]
    have hProd := mul_le_mul hD₁ hw (by positivity) (by positivity)
    calc
      _ ≤ (1+‖u‖)^k*(16*(20*(1/(4*t))*squareSum q*Real.exp ((1/(4*t))/2*squareSum q))*
        compactTorusHeat4 L (4*t) (w (i+1))) := mul_le_mul_of_nonneg_left hD₀ (by positivity)
      _ = (16*(20*(1/(4*t))*squareSum q*Real.exp ((1/(4*t))/2*squareSum q)))*
        ((1+‖u‖)^k*compactTorusHeat4 L (4*t) (w (i+1))) := by ac_rfl
      _ ≤ _ := hProd.trans_eq (by dsimp only [E]; ring)
  have hSeq := abs_firstDifference_le_of_bounded_secondDifference F hm (mul_nonneg hE (sq_nonneg _)) hBound hDiff
  have hMmul : 1 ≤ 2*(m:ℝ)*a := (div_le_iff₀ ha).1 hm₂
  have hMem : 2*M/(m:ℝ) ≤ 4*M*a := by
    apply (div_le_iff₀ hm₀).2
    nlinarith only [mul_le_mul_of_nonneg_left hMmul hM]
  have hDem : (m:ℝ)*(E*a^2) ≤ E*a := by
    have hN := (le_div_iff₀ ha).1 hm₁
    nlinarith only [mul_le_mul_of_nonneg_left hN (mul_nonneg hE ha.le)]
  have hV : w 1 = v := by simp only [w,h,one_nsmul]; abel
  have hU : w 0 = u := by simp [w]
  have hEq : |F 1-F 0| = (1+‖u‖)^k*|compactTorusHeat4 L t v-compactTorusHeat4 L t u| := by
    rw [show F 1-F 0 = (1+‖u‖)^k*(compactTorusHeat4 L t v-compactTorusHeat4 L t u) by
      dsimp only [F]; rw [hV,hU]; ring,abs_mul,abs_of_nonneg (by positivity)]
  rw [← hEq]
  exact hSeq.trans ((add_le_add hMem hDem).trans_eq (by dsimp only [a]; ring))

end FixedMass

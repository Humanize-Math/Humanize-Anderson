import Critical.AlarmMorreyStep
import FixedMass.RareDyadicMorreyLimit

/-! The order of quantifiers is crucial. At dyadic depth j the accumulated
moment need only be at most 16⁻ʲ eventually. Weak compactness uses these
bounds one fixed radius at a time. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory Set Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem recursion {θ C U : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) (hC : 0 ≤ C)
    (a : ℕ → ℕ → UnitTorus → ℝ)
    (h₀ : ∀ n z, a 0 n z ≤ U^2)
    (h : ∀ j, ∀ᶠ n in atTop, ∀ z, a (j+1) n z ≤ θ*a j n z + C*(1/16:ℝ)^j) :
    ∃ M q : ℝ, 0 ≤ M ∧ 1/2 ≤ q ∧ q < 1 ∧ ∀ j, ∀ᶠ n in atTop, ∀ z, a j n z ≤ M*q^j := by
  let q := (θ+1)/2
  have hq : θ < q := by dsimp [q]; linarith
  have hq' : 1/2 ≤ q := by dsimp [q]; linarith
  have hv : 0 < q - θ := sub_pos.mpr hq
  let M := U^2+C/(q-θ)
  have hc : C ≤ (q-θ)*M := (div_le_iff₀' hv).mp (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨M,q,by dsimp [M]; positivity,hq',by dsimp [q]; linarith,?_⟩
  intro j
  induction j with
  | zero =>
    filter_upwards with n
    intro z
    rw [pow_zero,mul_one]
    exact (h₀ n z).trans (le_add_of_nonneg_right (by positivity))
  | succ j ih =>
    filter_upwards [ih,h j] with n hn hs
    intro z
    refine (hs z).trans ((add_le_add (mul_le_mul_of_nonneg_left (hn z) hθ)
      (mul_le_mul hc (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16)
        (by linarith only [hq'] : (1:ℝ)/16 ≤ q) j) (by positivity) (hC.trans hc))).trans_eq ?_)
    rw [pow_succ]
    ring

private theorem error {U J F s c L E v u : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ E)
    (hF : v ≤ L^2*F) (hU : u ≤ U) (j : ℕ) (hE : E ≤ (1/16:ℝ)^j) :
    ((s*(1/2:ℝ)^(j+1)/L)^4 * v^2 / (2*c) + 8*J^2*E*u^2)/(c/2+6*J^2) ≤
      ((s^4*F^2/(2*c) + 8*J^2*U^2)/(c/2+6*J^2))*(1/16:ℝ)^j := by
  rw [div_mul_eq_mul_div,add_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine add_le_add ?_ ?_
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hv hF 2) (by positivity)) (by positivity)).trans ?_
    have ht : (1/2:ℝ)^(j+1) ≤ (1/2:ℝ)^j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
    calc
      _ ≤ (s*(1/2:ℝ)^j/L)^4 * (L^2*F)^2 / (2*c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (by positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hs.le)
            hL.le) _) (sq_nonneg _)) (by positivity)
      _ = _ := by
        rw [show (1/16:ℝ)^j = ((1/2:ℝ)^j)^4 by
          rw [← pow_mul,Nat.mul_comm,pow_mul]
          norm_num]
        field_simp
        ring
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
      (pow_le_pow_left₀ hu hU 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (he.trans hE))).trans_eq (by ring)

theorem dyadic {A : ℕ → DomainOp} {E L : ℕ → ℝ} {u : ℕ → UnitTorusDomain}
    {s c U F : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hL : ∀ n, 0 < L n) (he : ∀ n, 0 ≤ E n) (hE : Tendsto E atTop (𝓝 0))
    (hA : ∀ n, Decomposed (A n) (E n))
    (hGap : ∀ j : ℕ, ∀ᶠ n in atTop, LocalGap (A n) (s*(1/2:ℝ)^j/L n) c)
    (hU : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ U) (hF : ∀ n, ‖A n (u n)‖ ≤ L n^2*F) :
    ∃ M q : ℝ, 0 ≤ M ∧ 1/2 ≤ q ∧ q < 1 ∧ ∀ j : ℕ, ∀ᶠ n in atTop, ∀ z,
      torusLocalMass (unitGaugeCube z (s*(1/2:ℝ)^j/L n) 1) (u n:UnitTorusL2) ≤ M*q^j := by
  obtain ⟨J,_,hStep⟩ := contraction
  let θ := 6*J^2/(c/2+6*J^2)
  let C := (s^4*F^2/(2*c) + 8*J^2*U^2)/(c/2+6*J^2)
  have ht : θ < 1 := (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ (by positivity))
  refine recursion (U := U) (C := C) (by dsimp [θ]; positivity) ht (by dsimp [C]; positivity)
    (fun j n z => torusLocalMass (unitGaugeCube z (s*(1/2:ℝ)^j/L n) 1) (u n:UnitTorusL2)) ?_ ?_
  · intro n z
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (hU n) 2)
    rw [← complexL2_integral_norm_sq]
    exact setIntegral_le_integral ((Lp.memLp (u n:UnitTorusL2)).integrable_norm_pow
      (p := 2) (by decide)) (.of_forall fun _ => sq_nonneg _)
  · intro j
    filter_upwards [hGap (j+1),hE.eventually (gt_mem_nhds (by positivity : 0 < (1/16:ℝ)^j))]
      with n hg hn
    intro z
    have hr := hL n
    have h := hStep (hA n) (by positivity) hc hg z (u n)
    rw [show 2*(s*(1/2:ℝ)^(j+1)/L n) = s*(1/2:ℝ)^j/L n by rw [pow_succ]; ring] at h
    exact h.trans (add_le_add le_rfl (error hs hr hc (norm_nonneg _) (norm_nonneg _)
      (he n) (hF n) (hU n) j hn.le))

end Critical.Shield.Alarm.Morrey


import FixedMass.RareHeatOrder
import FixedMass.RareProfilePairing

/-! A norm form of the frequency-annulus argument in §7.2. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rareEuclideanHeat_diff_norm_le (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hOrder : ∀ x : ℝ, 0 ≤ x →
      |Real.exp (-(a*x)) - Real.exp (-(b*x))| ≤ |Real.exp (-(c*x)) - Real.exp (-(d*x))|)
    (u : EuclideanRealL2) :
    ‖rareEuclideanHeatAtTime a u - rareEuclideanHeatAtTime b u‖ ≤
      ‖rareEuclideanHeatAtTime c u - rareEuclideanHeatAtTime d u‖ := by
  let w (i : Bool) : ℝ := if i then 1 else -1
  let s (i : Bool) : ℝ := if i then a else b
  let t (i : Bool) : ℝ := if i then c else d
  have hs : ∀ i, 0 ≤ s i := fun i => by cases i <;> first | exact ha | exact hb
  have ht : ∀ i, 0 ≤ t i := fun i => by cases i <;> first | exact hc | exact hd
  have h := rareEuclideanHeat_sum_norm_le Finset.univ Finset.univ w s w t hs ht (fun x hx => by
    simpa [Fintype.univ_bool,w,s,t,sub_eq_add_neg] using hOrder x hx) u
  simpa [Fintype.univ_bool,w,s,t,sub_eq_add_neg] using h

theorem rareEuclideanHeat_diff_le_band (u : EuclideanRealL2) {α a b : ℝ}
    (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (hBand : α*a ≤ b) :
    ‖rareEuclideanHeatAtTime b u - rareEuclideanHeatAtTime a u‖ ≤
      ‖rareEuclideanHeatAtTime (α*a) u - rareEuclideanHeatAtTime ((1+α)*a) u‖ := by
  apply rareEuclideanHeat_diff_norm_le b a (α*a) ((1+α)*a) hb ha (mul_nonneg hα ha)
    (mul_nonneg (by positivity) ha) ?_ u
  intro x hx
  have he (r s : ℝ) : Real.exp (-(r*x)) - Real.exp (-(s*x)) =
      Real.exp (-(r*x)) * (1-Real.exp (-((s-r)*x))) := by
    rw [mul_sub,mul_one,← Real.exp_add,show -(r*x) + -((s-r)*x) = -(s*x) by ring]
  rw [he b a,he (α*a) ((1+α)*a),show (1+α)*a-α*a = a by ring]
  have hExp₁ : Real.exp (-(b*x)) ≤ Real.exp (-(α*a*x)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hBand hx))
  have hExp₂ : Real.exp (-(a*x)) ≤ Real.exp (-((a-b)*x)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (sub_le_self _ hb) hx))
  have hSub (r : ℝ) (hr : 0 ≤ r) : 0 ≤ 1 - Real.exp (-(r*x)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hx)))
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hSub (a-b) (sub_nonneg.mpr hba))),
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hSub a ha))]
  exact mul_le_mul hExp₁ (sub_le_sub_left hExp₂ 1) (hSub (a-b) (sub_nonneg.mpr hba)) (Real.exp_pos _).le

theorem rareEuclideanHeat_defect_norm_mono (u : EuclideanRealL2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖rareEuclideanHeatAtTime a u-u‖ ≤ ‖rareEuclideanHeatAtTime b u-u‖ := by
  have h := rareEuclideanHeat_diff_norm_le 0 a 0 b le_rfl ha le_rfl (ha.trans hab) (fun x hx => by
    simp only [zero_mul,neg_zero,Real.exp_zero]
    have hNon (r : ℝ) (hr : 0 ≤ r) : 0 ≤ 1-Real.exp (-(r*x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hx)))
    rw [abs_of_nonneg (hNon a ha),abs_of_nonneg (hNon b (ha.trans hab))]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab hx))) 1) u
  rw [rareEuclideanHeatAtTime,dif_neg (lt_irrefl _)] at h
  change ‖u-rareEuclideanHeatAtTime a u‖ ≤ ‖u-rareEuclideanHeatAtTime b u‖ at h
  simpa only [norm_sub_rev] using h

/-- Local frequency-band decay at geometrically spaced heat scales
implies the small-time rate of the weak solution. -/
theorem exists_rareHeatRate_of_geometric_bands
    (u : EuclideanRealL2) (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    {Q P q α ω C : ℝ} (hQ : 0 ≤ Q) (hP : 0 < P) (hq : 0 < q) (hq₁ : q < 1)
    (hScale : ∀ j, η j ≤ Q*q^j) (hLower : ∀ j, P*q^j ≤ η j)
    (hMono : ∀ j, η (j+1) ≤ η j)
    (hα : 0 ≤ α) (hRatio : ∀ j, α*(η j)^2 ≤ (η (j+1))^2)
    (hω : 0 < ω) (hC : 0 ≤ C) (p : ℕ)
    (hBand : ∀ j, ‖rareEuclideanHeatAtTime (α*(η j)^2) u -
      rareEuclideanHeatAtTime ((1+α)*(η j)^2) u‖ ≤ C*((j : ℝ)+1)^p*(η j)^ω) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t : ℝ, 0 < t → ‖rareEuclideanHeatAtTime t u-u‖ ≤ U*t^(ω/4) := by
  let θ := q ^ (ω/2)
  have hθ : 0 < θ := Real.rpow_pos_of_pos hq _
  have hθ₁ : θ < 1 := Real.rpow_lt_one hq.le hq₁ (half_pos hω)
  let v (j : ℕ) := ((j : ℝ)+1)^p * (q^j)^(ω/2)
  have hv : Tendsto v atTop (𝓝 0) :=
    tendsto_rare_geometric_polynomial (fun j => q^j) (fun j => pow_pos hq j)
      zero_le_one hq hq₁ (fun j => by rw [one_mul]) (half_pos hω) p
  obtain ⟨K,hK,hKV⟩ := cauchySeq_bdd hv.cauchySeq
  let M := K + v 0
  have hM : 0 ≤ M := add_nonneg hK.le (by dsimp only [v]; positivity)
  have hVM (j : ℕ) : v j ≤ M := by
    have h := hKV j 0
    rw [Real.dist_eq] at h
    change v j ≤ K + v 0
    linarith only [(le_abs_self (v j-v 0)).trans h.le]
  let D := C * Q^ω * M
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hQ _)) hM
  let t (j : ℕ) := (η j)^2
  let f (j : ℕ) := rareEuclideanHeatAtTime (t j) u
  have hStep (j : ℕ) : dist (f j) (f (j+1)) ≤ D*θ^j := by
    have h' := rareEuclideanHeat_diff_le_band u hα (sq_nonneg (η j)) (sq_nonneg (η (j+1)))
      (pow_le_pow_left₀ (hη (j+1)).le (hMono j) 2) (hRatio j)
    have hUpper : (η j)^ω ≤ Q^ω*(q^ω)^j := by
      refine (Real.rpow_le_rpow (hη j).le (hScale j) hω.le).trans_eq ?_
      rw [Real.mul_rpow hQ (pow_nonneg hq.le _),Real.rpow_pow_comm hq.le ω]
    have hωθ : q^ω = θ^2 := by
      rw [show ω = (ω/2)*2 by ring,Real.rpow_mul hq.le,Real.rpow_two]
    have hvEq : v j = ((j : ℝ)+1)^p * θ^j := by
      dsimp only [v,θ]
      rw [Real.rpow_pow_comm hq.le (ω/2)]
    rw [dist_comm,dist_eq_norm]
    calc
      _ ≤ C*((j : ℝ)+1)^p*(η j)^ω := h'.trans (hBand j)
      _ ≤ C*((j : ℝ)+1)^p*(Q^ω*(q^ω)^j) :=
        mul_le_mul_of_nonneg_left hUpper (mul_nonneg hC (by positivity))
      _ = C*Q^ω*v j*θ^j := by
        rw [hωθ,hvEq,show (θ^2)^j = θ^j*θ^j by rw [← pow_mul,Nat.mul_comm 2 j,pow_mul,pow_two]]
        ring
      _ ≤ D*θ^j := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hVM j) (mul_nonneg hC (Real.rpow_nonneg hQ _))) (pow_nonneg hθ.le _)
  have hηLim : Tendsto η atTop (𝓝 0) := by
    simpa only [pow_zero,Real.rpow_one,one_mul] using
      tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hScale zero_lt_one 0
  have htLim : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hηLim.pow 2
  have hfLim : Tendsto f atTop (𝓝 u) := (tendsto_rareEuclideanHeatAtTime_zero u).comp htLim
  have hDefect (j : ℕ) : ‖f j-u‖ ≤ (D/(1-θ))*θ^j := by
    rw [← dist_eq_norm,div_mul_eq_mul_div]
    exact dist_le_of_le_geometric_of_tendsto θ D hθ₁ hStep hfLim j
  let β := ω/4
  have hβ : 0 < β := by dsimp only [β]; positivity
  let J := P^(ω/2)*θ
  have hJ : 0 < J := mul_pos (Real.rpow_pos_of_pos hP _) hθ
  let U₀ := (D/(1-θ))/J
  have hU₀ : 0 ≤ U₀ := div_nonneg (div_nonneg hD (sub_pos.mpr hθ₁).le) hJ.le
  let U₁ := 2*‖u‖/(t 0)^β
  have ht₀ : 0 < t 0 := sq_pos_of_pos (hη 0)
  have hU₁ : 0 ≤ U₁ := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (Real.rpow_nonneg ht₀.le _)
  refine ⟨max U₀ U₁,hU₀.trans (le_max_left _ _),fun s hs => ?_⟩
  by_cases hSmall : s ≤ t 0
  · have hEx : ∃ n : ℕ, t n < s := (htLim.eventually (gt_mem_nhds hs)).exists
    let n := Nat.find hEx
    have hn : t n < s := Nat.find_spec hEx
    have hn₀ : n ≠ 0 := fun h => (not_lt_of_ge hSmall) (h ▸ hn)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
    have hnj : Nat.find hEx = j+1 := hj
    have hj₁ : s ≤ t j := le_of_not_gt (Nat.find_min hEx (by rw [hnj]; exact Nat.lt_succ_self j))
    have hj₂ : t (j+1) < s := by rw [← hnj]; exact Nat.find_spec hEx
    have hLowerPow : (P*q^(j+1))^2 ≤ s :=
      (pow_le_pow_left₀ (mul_nonneg hP.le (pow_nonneg hq.le _)) (hLower (j+1)) 2).trans hj₂.le
    have hRate : J*θ^j ≤ s^β := by
      have h := Real.rpow_le_rpow (sq_nonneg (P*q^(j+1))) hLowerPow hβ.le
      refine le_trans (le_of_eq ?_) h
      change (P^(ω/2)*θ)*θ^j = ((P*q^(j+1))^2)^β
      have hθEq : (q^(j+1))^(ω/2) = θ^(j+1) := (Real.rpow_pow_comm hq.le (ω/2) (j+1)).symm
      rw [← Real.rpow_natCast (P*q^(j+1)) 2,← Real.rpow_mul (mul_nonneg hP.le (pow_nonneg hq.le _)),
        show ((2 : ℕ) : ℝ)*β = ω/2 by dsimp only [β]; push_cast; ring,
        Real.mul_rpow hP.le (pow_nonneg hq.le _),hθEq,pow_succ]
      ring
    calc
      _ ≤ ‖f j-u‖ := rareEuclideanHeat_defect_norm_mono u hs.le hj₁
      _ ≤ (D/(1-θ))*θ^j := hDefect j
      _ ≤ U₀*s^β := by
        have h : θ^j ≤ s^β/J := (le_div_iff₀ hJ).2 (by simpa only [mul_comm] using hRate)
        have h' := mul_le_mul_of_nonneg_left h (div_nonneg hD (sub_pos.mpr hθ₁).le)
        refine h'.trans_eq ?_
        dsimp only [U₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _)
  · have hNorm : ‖rareEuclideanHeatAtTime s u‖ ≤ ‖u‖ :=
      ((rareEuclideanHeatAtTime s).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
        (rareEuclideanHeatAtTime_norm_le s) (norm_nonneg _)).trans_eq (one_mul _))
    calc
      _ ≤ ‖rareEuclideanHeatAtTime s u‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ 2*‖u‖ := by linarith only [hNorm]
      _ = U₁*(t 0)^β := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht₀ _).ne').symm
      _ ≤ U₁*s^β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀.le (le_of_not_ge hSmall) hβ.le) hU₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs.le _)

end FixedMass

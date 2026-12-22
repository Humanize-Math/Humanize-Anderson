import Critical.StayMultiplier
import Critical.HeatProbeBounds

/-!
# Four dimensional sums at the first contact

In units of S the Green integration time is T = 1/g². Differentiating
the finite sums at this time reduces both estimates to the heat trace.
The square costs only a logarithm. No infinite series is interchanged
with a time integral.
-/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass Modes
set_option maxHeartbeats 1300000

def traceMass : ℝ := ShortTest.heat_trace.choose

theorem traceMass_nonneg : 0 ≤ traceMass := ShortTest.heat_trace.choose_spec.1

variable {G : KineticMatrix} {S c g : ℝ}

/-- The recorded heat bound extends to the whole matrix cube,
including symbols given without a choice of record. -/
theorem massive_trace (hG : matrixCube G (1/8)) (hs : 0 < S)
    (s : Finset (Grid 4)) :
    S^2 * (∑ k ∈ s, Real.exp (-S * matrixSymbol G k)) ≤ traceMass := by
  have he : Record.Box.origin.matrix = 1 := by
    ext i j
    simp [Record.Box.matrix,Record.Box.origin]
  have ht := ShortTest.heat_trace.choose_spec.2 hs Record.Box.origin s
  rw [he] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sq_nonneg _)) ht
  intro k _
  rw [matrixSymbol_one,Real.exp_le_exp]
  have h : massiveFrequency 1 k ≤ 2*matrixSymbol G k := (matrixHeat G hG).lower k
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

private def discount (c S : ℝ) (G : KineticMatrix) (k : Grid 4) :=
  Real.exp (-c*S*matrixSymbol G k)

private theorem shifted_trace (hc : 0 < c) (hG : matrixCube G (1/8)) (hs : 0 < S)
    (s : Finset (Grid 4)) {t : ℝ} (ht : 0 ≤ t) :
    S^2 * (∑ k ∈ s, discount c S G k * freeHeatSymbol t (S*matrixSymbol G k)) ≤
      traceMass / (c+t)^2 := by
  rw [le_div_iff₀ (by positivity),mul_right_comm,← mul_pow]
  refine le_trans (le_of_eq ?_) (massive_trace hG (mul_pos hs (add_pos_of_pos_of_nonneg hc ht)) s)
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [discount,freeHeatSymbol,← Real.exp_add]
  congr 1
  ring

private theorem compare {U V : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ x y, HasDerivAt U x t ∧ HasDerivAt V y t ∧ x ≤ y) :
    U T - U 0 ≤ V T - V 0 := by
  have hd (t : ℝ) (ht : 0 ≤ t) :
      ∃ z, HasDerivAt (fun t => V t - U t) z t ∧ 0 ≤ z := by
    obtain ⟨x,y,hx,hy,hxy⟩ := h t ht
    exact ⟨y-x,hy.sub hx,sub_nonneg.mpr hxy⟩
  have hm : MonotoneOn (fun t => V t - U t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨z,hz,hp⟩ := hd t (interior_subset ht)
      rw [hz.deriv]
      exact hp
  have hh : V 0 - U 0 ≤ V T - U T := hm Set.left_mem_Ici hT hT
  linarith only [hh]

theorem green_time (G : KineticMatrix) (S g : ℝ) (k : Grid 4) :
    greenSymbol G S g k = cutoffGreenSymbol ((g^2)⁻¹) (S*matrixSymbol G k) := by
  unfold greenSymbol cutoffGreenSymbol freeHeatSymbol
  rw [show -(S/g^2)*matrixSymbol G k = -((g^2)⁻¹)*(S*matrixSymbol G k) by ring,
    div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem green_linear_bound (hc : 0 < c) (hG : matrixCube G (1/8)) (hs : 0 < S)
    (g : ℝ) (s : Finset (Grid 4)) :
    S^2 * (∑ k ∈ s, Real.exp (-c*S*matrixSymbol G k) * greenSymbol G S g k) ≤
      traceMass / c := by
  let U (t : ℝ) := S^2 * ∑ k ∈ s,
    discount c S G k * cutoffGreenSymbol t (S*matrixSymbol G k)
  let V (t : ℝ) := -traceMass/(c+t)
  have he := compare (U := U) (V := V) (inv_nonneg.mpr (sq_nonneg g))
  have hd (t : ℝ) (ht : 0 ≤ t) :
      ∃ x y, HasDerivAt U x t ∧ HasDerivAt V y t ∧ x ≤ y := by
    have hu := HasDerivAt.sum (u := s) (fun k _ =>
      (hasDerivAt_cutoffGreenSymbol (τ := t) (mul_pos hs ((matrixHeat G hG).pos k))).const_mul
        (discount c S G k))
    have hv : HasDerivAt V (traceMass/(c+t)^2) t := by
      convert (hasDerivAt_const t (-traceMass)).div ((hasDerivAt_id' t).const_add c)
        (add_pos_of_pos_of_nonneg hc ht).ne' using 1
      ring
    exact ⟨_,_,hu.const_mul (S^2),hv,shifted_trace hc hG hs s ht⟩
  have h₀ : U 0 = 0 := by simp [U,cutoffGreenSymbol,freeHeatSymbol]
  have h := he hd
  dsimp only [V] at h
  rw [h₀,sub_zero,add_zero,neg_div,neg_div,sub_neg_eq_add] at h
  simp_rw [green_time]
  exact h.trans (add_le_of_nonpos_left
    (neg_nonpos.mpr (div_nonneg traceMass_nonneg (by positivity))))

theorem green_log_bound (hc : 0 < c) (hG : matrixCube G (1/8)) (hs : 0 < S)
    (g : ℝ) (s : Finset (Grid 4)) :
    S^2 * (∑ k ∈ s, Real.exp (-c*S*matrixSymbol G k) * (greenSymbol G S g k)^2) ≤
      2*traceMass * (Real.log (c+(g^2)⁻¹) - Real.log c) := by
  let U (t : ℝ) := S^2 * ∑ k ∈ s,
    discount c S G k * (cutoffGreenSymbol t (S*matrixSymbol G k))^2
  let V (t : ℝ) := 2*traceMass*Real.log (c+t)
  have hd (t : ℝ) (ht : 0 ≤ t) :
      ∃ x y, HasDerivAt U x t ∧ HasDerivAt V y t ∧ x ≤ y := by
    let A (k : Grid 4) := S*matrixSymbol G k
    have hp (k) : 0 < A k := mul_pos hs ((matrixHeat G hG).pos k)
    have hu := HasDerivAt.sum (u := s) fun k _ =>
      ((hasDerivAt_cutoffGreenSymbol (τ := t) (hp k)).pow 2).const_mul (discount c S G k)
    have hct := add_pos_of_pos_of_nonneg hc ht
    have hv : HasDerivAt V (2*traceMass/(c+t)) t := by
      convert (((hasDerivAt_id' t).const_add c).log hct.ne').const_mul (2*traceMass) using 1
      ring
    refine ⟨_,_,hu.const_mul (S^2),hv,?_⟩
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (shifted_trace hc hG hs s ht)
      (show 0 ≤ 2*(c+t) by positivity)).trans_eq (by field_simp; ring))
    rw [mul_left_comm (2*(c+t)),Finset.mul_sum (s := s) (a := 2*(c+t))]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Finset.sum_le_sum
    intro k _
    norm_num
    have hb : cutoffGreenSymbol t (A k) ≤ c+t :=
      (cutoffGreenSymbol_le_time (hp k)).trans (le_add_of_nonneg_left hc.le)
    have h₁ := mul_le_mul_of_nonneg_right hb (freeHeatSymbol_pos t (A k)).le
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*discount c S G k by
      unfold discount; positivity)
    change discount c S G k * (2 * cutoffGreenSymbol t (A k) * freeHeatSymbol t (A k)) ≤
      2*(c+t)*(discount c S G k * freeHeatSymbol t (A k))
    linarith only [h₂]
  have h := compare (U := U) (V := V) (inv_nonneg.mpr (sq_nonneg g)) hd
  have h₀ : U 0 = 0 := by simp [U,cutoffGreenSymbol,freeHeatSymbol]
  dsimp only [V] at h
  rw [h₀,sub_zero,add_zero,← mul_sub] at h
  simp_rw [green_time]
  exact h


/-- Heat remainder at the smoothing radius √S/g. -/
theorem heat_square_bound (hG : matrixCube G (1/8)) (hs : 0 < S)
    (hg : 0 < g) (s : Finset (Grid 4)) :
    S^2 * (∑ k ∈ s, (heatSymbol G S g k)^2) ≤ traceMass*g^4 := by
  have ht := massive_trace hG (div_pos hs (sq_pos_of_pos hg)) s
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← pow_mul] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sq_nonneg _)) ht
  intro k _
  have hx : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  rw [heatSymbol,sq]
  exact mul_le_of_le_one_left (freeHeatSymbol_pos _ _).le
    (freeHeatSymbol_le_one (by positivity) hx.le)

private theorem log_bound (hc : 0 < c) (hg : 0 < g) (hu : g ≤ 1) :
    Real.log (c+(g^2)⁻¹) - Real.log c ≤ (1/c+32)*g^(-1/16:ℝ) := by
  have h₁ : 1 ≤ (g^2)⁻¹ :=
    (one_le_inv₀ (sq_pos_of_pos hg)).mpr (pow_le_one₀ hg.le hu)
  have he : c+(g^2)⁻¹ ≤ (c+1)*(g^2)⁻¹ := by
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right hc.le h₁) le_rfl
  have hlog := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_pow] at hlog
  have hh := Real.log_le_sub_one_of_pos (show 0 < (c+1)/c by positivity)
  rw [Real.log_div (by positivity) hc.ne',add_div,div_self hc.ne'] at hh
  have hp := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hg (-1/16:ℝ))
  rw [Real.log_rpow hg] at hp
  have hw : 1 ≤ g^(-1/16:ℝ) := by
    rw [neg_div,Real.rpow_neg hg.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hg _)).mpr
      (Real.rpow_le_one hg.le hu (by norm_num))
  push_cast at hlog
  linarith only [hlog,hh,hp,le_mul_of_one_le_right (show 0 ≤ 1/c by positivity) hw]

def greenCost (c : ℝ) :=
  traceMass/c + 2*traceMass*(1/c+32) + traceMass

theorem greenCost_nonneg (hc : 0 < c) : 0 ≤ greenCost c := by
  have ht := traceMass_nonneg
  unfold greenCost
  positivity

theorem green_sums (hc : 0 < c) (hG : matrixCube G (1/8)) (hs : 0 < S)
    (hg : 0 < g) (hu : g ≤ 1) (s : Finset (Grid 4)) :
    S^2 * (∑ k ∈ s, Real.exp (-c*S*matrixSymbol G k) * greenSymbol G S g k) ≤ greenCost c ∧
    S^2 * (∑ k ∈ s, Real.exp (-c*S*matrixSymbol G k) * (greenSymbol G S g k)^2) ≤
      greenCost c * g^(-1/16:ℝ) ∧
    S^2 * (∑ k ∈ s, (heatSymbol G S g k)^2) ≤ greenCost c*g^4 := by
  have ht := traceMass_nonneg
  have ha : 0 ≤ traceMass/c := by positivity
  have hb : 0 ≤ 2*traceMass*(1/c+32) := by positivity
  refine ⟨(green_linear_bound hc hG hs g s).trans ?_,(green_log_bound hc hG hs g s).trans ?_,
    (heat_square_bound hG hs hg s).trans ?_⟩
  · exact (le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right ht)
  · refine (mul_le_mul_of_nonneg_left (log_bound hc hg hu)
      (show 0 ≤ 2*traceMass by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right ht))
      (Real.rpow_nonneg hg.le _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg ha hb))
      (by positivity)


end Critical.Stay

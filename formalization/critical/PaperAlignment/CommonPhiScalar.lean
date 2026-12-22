import Critical.OriginWindow

/-! Uniform initial contractions for a fixed ellipticity cube. No
shrinking anisotropy is required by the first three lattice estimates.
The differentiated covariance coefficient is isolated separately. -/

noncomputable section
namespace Critical.Shield.Prescribed
open Filter Topology
open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
open Tangent.Origin Tangent.Radii
set_option maxHeartbeats 600000

private theorem abs_estimate {ι : Type} {f : ι → ℝ} (h : Summable f) : |∑' k, f k| ≤ ∑' k, |f k| := by
  rw [abs_le]
  exact ⟨hasSum_le (fun k => neg_abs_le _) h.abs.hasSum.neg h.hasSum,
    hasSum_le (fun k => le_abs_self _) h.hasSum h.abs.hasSum⟩

theorem broad_series (m : UnitTorusMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {L ℓ : ℝ} {Q : KineticMatrix},
      N ≤ L → 1 ≤ ℓ → ℓ^6 ≤ Real.sqrt N →
      matrixCube Q (1/8) →
      let ε := Real.exp (-L)
      let τ := (ε*ℓ)^2
      |sumI m ε τ Q| ≤ C/ε^2 ∧ |jetI m ε τ Q| ≤ C/ε^2 ∧
        |sumZ m ε τ Q| ≤ C*(1+Real.log ℓ) := by
  obtain ⟨A,hA,h⟩ := first_control m
  obtain ⟨B,hB,hb⟩ := first_jet_cost m
  obtain ⟨U,hU,hu⟩ := log_uniform m
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hb.and hu)
  let C := A+B+U
  have hc : 0 < C := by unfold C;positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (4*m.radius),
    eventually_ge_atTop R] with N hn hx hr
  intro M ℓ Q hM ht he hQ'
  let L := Real.exp M
  have hL : N ≤ L := hM.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp M))
  rw [Real.exp_neg]
  have hl : 0 < L := by linarith only [hn,hL]
  have hw := zero_lt_one.trans_le ht
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hz : ℓ^2 ≤ L := (pow_le_pow_right₀ ht (by decide : 2 ≤ 6)).trans
    (he.trans ((show Real.sqrt N ≤ N by nlinarith only [Real.sq_sqrt (show 0 ≤ N by linarith only [hn]),hs]).trans hL))
  have hy : 2*ℓ^2 ≤ L^2 := by nlinarith only [hn,hL,hz]
  have hp : 0 < (L⁻¹*ℓ)^2 := by positivity
  have ht' : (L⁻¹*ℓ)^2 ≤ 1 := by
    rw [mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    linarith only [hy,sq_nonneg ℓ]
  obtain ⟨hb',hu'⟩ := hR L (hr.trans hL)
  obtain ⟨hm,hc'⟩ := h (by linarith only [hn,hL]) (hx.trans hL) hp ht' hQ'
  obtain ⟨hm',hf⟩ := hb' hp ht' hQ'
  obtain ⟨ha,ha'⟩ := hu' ht hy hQ'
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [sumI,abs_of_nonneg (tsum_nonneg (first_nn m hp hQ' _)),inv_pow,div_inv_eq_mul]
    exact hc'.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [hA,hB,hU]) (sq_nonneg _))
  · rw [jetI,inv_pow,div_inv_eq_mul]
    exact ((abs_estimate hm').trans hf).trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [hA,hB,hU]) (sq_nonneg _))
  · exact ha'.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [hA,hB,hU])
      (add_nonneg zero_le_one (Real.log_nonneg ht)))

variable {N A L θ g t C H J ℓ M d w a : ℝ}
variable {φ : UnitTorusMollifier} {Q : KineticMatrix} {ε c : ℝ}

theorem broad_bounds (hI : |sumI φ ε ((ε*ℓ)^2) Q| ≤ H/ε^2)
    (hI' : |jetI φ ε ((ε*ℓ)^2) Q| ≤ H/ε^2)
    (hB : |sumZ φ ε ((ε*ℓ)^2) Q| ≤ H*(1+Real.log ℓ))
    (hB' : |jetSum φ ε ((ε*ℓ)^2) Q - d| ≤ C/2*(t^2)⁻¹)
    (hH : 0 < H) (hc : 32 ≤ C) (hC : 10*H ≤ C) (hr : C+2 ≤ t)
    (hs : Small t g ℓ) (he : 0 < ε) (hm : |c-1| ≤ t*g^2/ε^2) :
    (contractions φ Q ε ℓ c).Bounds C t g ℓ d := by
  have ht := zero_lt_one.trans_le hs.unit
  have hl := zero_lt_one.trans_le hs.lower
  have h₀ : H ≤ C/8 := by linarith only [hC,hH]
  have h₁ : H ≤ t := by linarith only [hC,hH,hr]
  refine ⟨hc,hr,(scale_sum he hI).trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)),
    (scale_sum he hI').trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)),?_,?_,?_,
    zero_bound (by positivity)⟩
  · have hb : 1+Real.log ℓ ≤ t^2 := by linarith only [Real.log_le_sub_one_of_pos hl,hs.upper]
    exact hB.trans ((mul_le_mul h₁ hb (by linarith only [Real.log_nonneg hs.lower]) ht.le).trans
      ((pow_succ' t 2).ge.trans (pow_le_pow_right₀ hs.unit (by decide : 3 ≤ 4))))
  · exact hB'
  refine (scale_sum (ℓ := ℓ) he hm).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hs.upper 2)
    (by positivity : 0 ≤ t*g^2)).trans_eq (by ring)

def BroadWindow (φ : UnitTorusMollifier) (J C N : ℝ) : Prop :=
  ∀ {A θ L g c d : ℝ} {Q : KineticMatrix}, Fit N A θ → A ≤ L → L ≤ A+1 →
    0 < g → g^2*N ≤ 64 → |c-1| ≤ 2*J*g^2/(Real.exp (-L))^2 →
    matrixCube Q (1/8) →
    let ℓ := stretch N A θ L
    |jetSum φ (Real.exp (-L)) ((Real.exp (-L)*ℓ)^2) Q-d| ≤ C/2*N^(-1/50:ℝ) →
    Small (root N) g ℓ ∧
      (contractions φ Q (Real.exp (-L)) ℓ c).Bounds C (root N) g ℓ d

theorem broad_window (φ : UnitTorusMollifier) :
    ∀ᶠ C in atTop, ∀ J, ∀ᶠ N in atTop, BroadWindow φ J C N := by
  obtain ⟨H,hH,hh⟩ := broad_series φ
  filter_upwards [eventually_ge_atTop (32:ℝ),eventually_ge_atTop (10*H)] with C hc hC
  intro J
  filter_upwards [hh,grows.eventually (eventually_ge_atTop (C+2)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2*J))] with N hN h₁ h₂ h₃
  intro A θ L g c d Q p hl hu hg hq hm hQ ℓ hjet
  have hn := zero_lt_one.trans p.positive
  have hL := p.low.trans hl
  have hs : Small (root N) g ℓ := small p hl hu (by linarith only [hc,h₁]) h₂ hg hq
  have hr : ℓ^6 ≤ Real.sqrt N := by
    rw [← fifty hn]
    exact (pow_le_pow_left₀ (zero_le_one.trans hs.lower) hs.upper 6).trans
      ((pow_mul (root N) 2 6).ge.trans (pow_le_pow_right₀ hs.unit (by decide : 2*6 ≤ 50)))
  obtain ⟨hI,hI',hB⟩ := hN hL hs.lower hr hQ
  rw [← square hn] at hjet
  refine ⟨hs,broad_bounds hI hI' hB hjet hH hc hC h₁ hs (Real.exp_pos _) ?_⟩
  exact hm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) (sq_nonneg _))

end Critical.Shield.Prescribed

import PAM4D.WilsonClock

/-!
# Positive tail-rate Wilson clock

Scaling the heat-time coordinate conjugates a clock of positive tail
rate to the unit-rate clock. The spatial and damping parameters scale
together so that the physical matching time remains `ρ²`.
-/

open Filter Set
open scoped Topology

noncomputable section
namespace PAM4D

def wilsonSectorFullEnd (ε ρ γ a : ℝ) : ℝ :=
  wilsonFullEnd (Real.sqrt a * ε) (Real.sqrt a * ρ) (γ / a)

def wilsonSectorHeatTime (ε ρ γ a t : ℝ) : ℝ :=
  a⁻¹ * wilsonHeatTime (Real.sqrt a * ε) (Real.sqrt a * ρ) (γ / a) t

def wilsonSectorRadius (ρ γ a s : ℝ) : ℝ :=
  (Real.sqrt a)⁻¹ * wilsonRadius (Real.sqrt a * ρ) (γ / a) (a * s)

def wilsonSectorJacobian (ρ γ a s : ℝ) : ℝ :=
  a⁻¹ * wilsonClockJacobian (Real.sqrt a * ρ) (γ / a) (a * s)

def wilsonSectorTailClock (ε ρ γ a s : ℝ) : ℝ :=
  wilsonSectorFullEnd ε ρ γ a - (2*γ/a) * Real.exp (-a*s/2)

private theorem wilsonSector_shortEnd {ε ρ a : ℝ} (ha : 0 < a) :
    wilsonShortEnd (Real.sqrt a * ε) (Real.sqrt a * ρ) = wilsonShortEnd ε ρ := by
  unfold wilsonShortEnd
  rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr ha).ne']

private theorem wilsonSector_scaledRadius_sq {ρ a : ℝ} (ha : 0 < a) :
    (Real.sqrt a * ρ)^2 = a * ρ^2 := by rw [mul_pow, Real.sq_sqrt ha.le]

theorem wilsonSectorFullEnd_eq {ε ρ γ a : ℝ} (ha : 0 < a) :
    wilsonSectorFullEnd ε ρ γ a = wilsonShortEnd ε ρ + (2 * γ / a) * Real.exp (-a * ρ ^ 2 / 2) := by
  unfold wilsonSectorFullEnd wilsonFullEnd
  rw [wilsonSector_shortEnd ha, wilsonSector_scaledRadius_sq ha, ← neg_mul]
  ring

theorem wilsonSectorTailClock_hasDerivAt (ε ρ γ : ℝ) {a s : ℝ} (ha : 0 < a) :
    HasDerivAt (wilsonSectorTailClock ε ρ γ a) (γ * Real.exp (-a*s/2)) s := by
  have hArg : HasDerivAt (fun v : ℝ ↦ -a*v/2) (-a/2) s := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul (-a)).div_const 2)
  have h := (hasDerivAt_const s (wilsonSectorFullEnd ε ρ γ a)).sub
    (hArg.exp.const_mul (2*γ/a))
  convert h using 1
  field_simp
  ring

theorem wilsonSectorTailClock_lt_full (ε ρ : ℝ) {γ a s : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    wilsonSectorTailClock ε ρ γ a s < wilsonSectorFullEnd ε ρ γ a := by
  unfold wilsonSectorTailClock
  exact sub_lt_self _ (mul_pos (by positivity) (Real.exp_pos _))

theorem wilsonSectorTailClock_gt_short (ε : ℝ) {ρ γ a s : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hs : ρ^2 < s) : wilsonShortEnd ε ρ < wilsonSectorTailClock ε ρ γ a s := by
  unfold wilsonSectorTailClock
  rw [wilsonSectorFullEnd_eq ha]
  have hExp : Real.exp (-a*s/2) < Real.exp (-a*ρ^2/2) := by
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos ha (sub_pos.mpr hs)]
  have h := mul_lt_mul_of_pos_left hExp (by positivity : 0 < 2*γ/a)
  linarith

theorem wilsonSectorHeatTime_tailClock (ε : ℝ) {ρ γ a s : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hs : ρ^2 < s) : wilsonSectorHeatTime ε ρ γ a (wilsonSectorTailClock ε ρ γ a s) = s := by
  have hShort := wilsonSectorTailClock_gt_short ε hγ ha hs
  unfold wilsonSectorHeatTime wilsonHeatTime
  rw [wilsonSector_shortEnd ha,if_neg (not_le_of_gt hShort)]
  have hExp : (wilsonSectorFullEnd ε ρ γ a - wilsonSectorTailClock ε ρ γ a s) / (2*(γ/a)) =
      Real.exp (-a*s/2) := by
    unfold wilsonSectorTailClock
    rw [sub_sub_cancel]
    field_simp
  change a⁻¹ * (-2 * Real.log ((wilsonSectorFullEnd ε ρ γ a -
    wilsonSectorTailClock ε ρ γ a s)/(2*(γ/a)))) = s
  rw [hExp,Real.log_exp]
  field_simp

theorem wilsonSectorJacobian_eq {ρ γ a s : ℝ} (ha : 0 < a) :
    wilsonSectorJacobian ρ γ a s = if s ≤ ρ^2 then 2*s else γ⁻¹ * Real.exp (a*s/2) := by
  unfold wilsonSectorJacobian wilsonClockJacobian
  simp only [wilsonSector_scaledRadius_sq ha, mul_le_mul_left ha]
  split
  · field_simp
    ring
  · rw [inv_div]
    rw [← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ ha.ne', one_div]

theorem wilsonSectorRadius_head {ρ γ a s : ℝ} (ha : 0 < a) (_hs : 0 ≤ s)
    (hHead : s ≤ ρ^2) : wilsonSectorRadius ρ γ a s = Real.sqrt s := by
  unfold wilsonSectorRadius wilsonRadius
  rw [wilsonSector_scaledRadius_sq ha, if_pos (mul_le_mul_of_nonneg_left hHead ha.le),
    Real.sqrt_mul ha.le, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr ha).ne']

theorem wilsonSectorHeatTime_head {ε ρ γ a t : ℝ} (ha : 0 < a)
    (ht : t ≤ wilsonShortEnd ε ρ) : wilsonSectorHeatTime ε ρ γ a t = ε^2 * Real.exp (2*t) := by
  unfold wilsonSectorHeatTime wilsonHeatTime
  rw [wilsonSector_shortEnd ha,if_pos ht,wilsonSector_scaledRadius_sq ha, ← mul_assoc,
    inv_mul_cancel_left₀ ha.ne']

theorem wilsonSectorHeatTime_zero {ε ρ γ a : ℝ}
    (hε : 0 < ε) (hερ : ε ≤ ρ) (ha : 0 < a) :
    wilsonSectorHeatTime ε ρ γ a 0 = ε^2 := by
  have hStart : 0 ≤ wilsonShortEnd ε ρ :=
    Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa only [one_mul] using hερ))
  simp only [wilsonSectorHeatTime_head ha hStart,mul_zero,Real.exp_zero,mul_one]

theorem wilsonSectorRadius_tail {ρ γ a s : ℝ} (ha : 0 < a) (hTail : ρ^2 < s) :
    wilsonSectorRadius ρ γ a s =
      ρ * Real.exp ((2*γ/a) * (Real.exp (-a*ρ^2/2) - Real.exp (-a*s/2))) := by
  unfold wilsonSectorRadius wilsonRadius wilsonTailRadius
  rw [wilsonSector_scaledRadius_sq ha, if_neg (not_le_of_gt (mul_lt_mul_of_pos_left hTail ha)),
    ← mul_assoc, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr ha).ne']
  congr 2
  ring_nf

theorem wilsonSectorRadius_heatTime {ε ρ γ a t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) :
    wilsonSectorRadius ρ γ a (wilsonSectorHeatTime ε ρ γ a t) = ε * Real.exp t := by
  have hS := Real.sqrt_pos.mpr ha
  unfold wilsonSectorRadius wilsonSectorHeatTime
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
    wilsonRadius_heatTime (mul_pos hS hε) (mul_pos hS hρ) (div_pos hγ ha) ht,
    ← mul_assoc, inv_mul_cancel_left₀ hS.ne']

theorem wilsonSectorHeatTime_hasDerivAt {ε ρ γ a t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) (hCorner : t ≠ wilsonShortEnd ε ρ) :
    HasDerivAt (wilsonSectorHeatTime ε ρ γ a)
      (wilsonSectorJacobian ρ γ a (wilsonSectorHeatTime ε ρ γ a t)) t := by
  have hS := Real.sqrt_pos.mpr ha
  have h := (wilsonHeatTime_hasDerivAt (mul_pos hS hε) (mul_pos hS hρ) (div_pos hγ ha) ht
    (by simpa only [wilsonSector_shortEnd ha] using hCorner)).const_mul a⁻¹
  unfold wilsonSectorHeatTime wilsonSectorJacobian
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  exact h

theorem wilsonSectorHeatTime_tendsto_terminal (ε ρ γ : ℝ) {a : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) :
    Tendsto (wilsonSectorHeatTime ε ρ γ a)
      (𝓝[<] (wilsonSectorFullEnd ε ρ γ a)) atTop := by
  have h := (wilsonHeatTime_tendsto_terminal (Real.sqrt a * ε) (Real.sqrt a * ρ)
    (γ/a) (div_pos hγ ha)).atTop_mul_const (inv_pos.mpr ha)
  refine h.congr' (.of_forall fun t ↦ ?_)
  unfold wilsonSectorHeatTime
  exact mul_comm _ _

theorem angledConvolutionPath4_wilsonSector_terminal (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m*u).re)
    (ε ρ γ : ℝ) {a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    Tendsto (fun t ↦ angledConvolutionPath4 L hu huRe m (wilsonSectorHeatTime ε ρ γ a t))
      (𝓝[<] (wilsonSectorFullEnd ε ρ γ a)) (𝓝 (angledConvolutionResolvent4 L hu huRe m hm)) :=
  (angledConvolutionPath4_tendsto_resolvent L hu huRe m hm).comp
    (wilsonSectorHeatTime_tendsto_terminal ε ρ γ hγ ha)

end PAM4D

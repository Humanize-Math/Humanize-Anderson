import Critical.CapGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Transport of the unscaled mean at a fixed terminal radius

The time coordinate is minus the cutoff length, increasing on the backward
path. A zero length piece can record a switch at either endpoint. Only the
two endpoint measurements incur an error from (scalm).
-/

noncomputable section
namespace Critical.Cap
open Set

/-- Smooth pieces of the physical mean, with a possible jump after each piece.
The parameters `V` and `J` bound the unscaled speed and individual jumps. -/
structure HeldMean (L₀ L₁ μ₀ μ₁ : ℝ) where
  k : ℕ
  t : ℕ → ℝ
  start : t 0 = -L₀
  stop : t k = -L₁
  mono : Monotone t
  z : ℕ → ℝ
  first : z 0 = μ₀
  last : z k = μ₁
  f : ℕ → ℝ → ℝ
  f' : ℕ → ℝ → ℝ
  V : ℝ
  J : ℝ
  step : ∀ i < k, f i (t i) = z i ∧ ContinuousOn (f i) (Icc (t i) (t (i+1))) ∧
    (∀ x ∈ Ioo (t i) (t (i+1)), HasDerivAt (f i) (f' i x) x ∧ |f' i x| ≤ V) ∧
    |z (i+1) - f i (t (i+1))| ≤ J

namespace HeldMean

variable {L₀ L₁ μ₀ μ₁ : ℝ} (p : HeldMean L₀ L₁ μ₀ μ₁)

include p in
theorem order : L₁ ≤ L₀ := by
  have ht := p.mono (Nat.zero_le p.k)
  rw [p.start,p.stop] at ht
  exact neg_le_neg_iff.mp ht

private theorem piece {a b V : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x ∧ |f' x| ≤ V) :
    |f b - f a| ≤ V * (b-a) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f f' h hc (fun x hx => (hf x hx).1)
  have ht := (hf x hx).2
  rw [he,abs_div,abs_of_pos (sub_pos.mpr h)] at ht
  exact (div_le_iff₀ (sub_pos.mpr h)).mp ht

/-- The total variation estimate up to an arbitrary switch. -/
theorem prefix_bound (m : ℕ) (hm : m ≤ p.k) :
    |p.z m - μ₀| ≤ p.V*(p.t m - p.t 0) + m*p.J := by
  induction m with
  | zero => simp [p.first]
  | succ i ih =>
    obtain ⟨h₀,hc,hf,hj⟩ := p.step i hm
    have hs := piece (p.mono (Nat.le_succ i)) hc hf
    rw [h₀] at hs
    refine (abs_sub_le _ (p.z i) _).trans (add_le_add
      ((abs_sub_le _ (p.f i (p.t (i+1))) _).trans (add_le_add hj hs))
      (ih (Nat.le_of_succ_le hm)) |>.trans ?_)
    push_cast
    exact le_of_eq (by ring)

/-- (Mhold) before normalization by the coupling or multiplication by the radius. -/
theorem movement : |μ₁ - μ₀| ≤ p.V*(L₀-L₁) + p.k*p.J := by
  have h := p.prefix_bound p.k le_rfl
  rw [p.last,p.start,p.stop,neg_sub_neg] at h
  exact h

end HeldMean

/-- Data at one fixed radius on the reached part of a backward dyadic strip.
The old and new measuring schemes at the lower end need not agree. -/
structure Hold (B u a q : ℝ) where
  N : ℝ
  L₀ : ℝ
  L₁ : ℝ
  q₀ : ℝ
  a₀ : ℝ
  a₁ : ℝ
  d : ℝ
  μ₀ : ℝ
  μ₁ : ℝ
  path : HeldMean L₀ L₁ μ₀ μ₁
  pos : 0 < N
  left : N ≤ L₁
  right : L₀ ≤ 2*N
  oldClock : |2*Real.pi^2/q₀ - L₀| ≤ N/4
  newClock : |2*Real.pi^2/q - L₁| ≤ N/4
  prior : u = a₀/q₀
  radius : d ∈ Ioc (0:ℝ) 1
  oldScale : |a₀ - d^2*μ₀| ≤ B/60*q₀
  newScale : |a₁ - d^2*μ₁| ≤ B/60*q
  motion : path.V*(L₀-L₁) + path.k*path.J ≤ B/60*q
  scheme : |a-a₁| ≤ B/20*q

namespace Hold

variable {B u a q : ℝ} (h : Hold B u a q)

private theorem clock {L N v : ℝ} (hn : 0 < N) (hl : N ≤ L) (hr : L ≤ 2*N)
    (he : |2*Real.pi^2/v-L| ≤ N/4) :
    0 < v ∧ 3*N/4 ≤ 2*Real.pi^2/v ∧ 2*Real.pi^2/v ≤ 9*N/4 := by
  obtain ⟨hl',hu'⟩ := abs_le.mp he
  have hlo : 3*N/4 ≤ 2*Real.pi^2/v := by linarith only [hl',hl]
  refine ⟨?_,hlo,by linarith only [hu',hr]⟩
  by_contra! h
  have hle := div_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*Real.pi^2 by positivity) h
  linarith only [hle,hlo,hn]

/-- The usual clock window alone implies positivity and the coupling ratio bound. -/
theorem ratio : 0 < h.q₀ ∧ 0 < q ∧ 1/3 ≤ h.q₀/q ∧ h.q₀/q ≤ 3 := by
  obtain ⟨h₀,hl₀,hu₀⟩ := clock h.pos (h.left.trans h.path.order) h.right h.oldClock
  obtain ⟨h₁,hl₁,hu₁⟩ := clock h.pos h.left (h.path.order.trans h.right) h.newClock
  have hp : 0 < 2*Real.pi^2/h.q₀ := div_pos (by positivity) h₀
  have he : 2*Real.pi^2/q / (2*Real.pi^2/h.q₀) = h.q₀/q := by
    have hπ := Real.pi_pos
    field_simp
    ring
  refine ⟨h₀,h₁,?_⟩
  rw [← he,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [hu₀,hl₁]
  · linarith only [hl₀,hu₁]

/-- The mean is transported in physical units. Apply (scalm) at each end only. -/
theorem unnormalized : |h.a₁ - h.a₀| ≤ B/12*q := by
  obtain ⟨-,h₁,-,hu⟩ := h.ratio
  have hb : 0 ≤ B/60 := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans h.newScale) h₁
  have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ h₁).mp hu) hb
  have hd : h.d^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ h.radius.1.le h.radius.2 2
  have hm : |h.d^2*h.μ₁-h.d^2*h.μ₀| ≤ B/60*q := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (h.path.movement.trans h.motion)
  have hold := h.oldScale.trans he
  rw [abs_sub_comm] at hold
  refine (abs_sub_le _ (h.d^2*h.μ₁) _).trans (add_le_add h.newScale
    ((abs_sub_le _ (h.d^2*h.μ₀) _).trans (add_le_add hm hold)) |>.trans ?_)
  exact le_of_eq (by ring)

include h in
/-- Normalize only after comparing the actual unscaled endpoint data. -/
theorem reset : Reset B u (a/q) := by
  obtain ⟨h₀,h₁,hl,hu⟩ := h.ratio
  refine ⟨h.q₀/q,h.a₁/q,hl,hu,?_,?_⟩
  · have he : h.q₀/q*u = h.a₀/q := by
      refine (congrArg (fun x => h.q₀/q*x) h.prior).trans ?_
      dsimp
      field_simp
      ring
    rw [he,← sub_div,abs_div,abs_of_pos h₁,div_le_iff₀ h₁]
    exact h.unnormalized
  · rw [← sub_div,abs_div,abs_of_pos h₁,div_le_iff₀ h₁]
    exact h.scheme

end Hold
end Critical.Cap


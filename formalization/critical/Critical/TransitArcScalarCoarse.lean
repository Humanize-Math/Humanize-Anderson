import Critical.TransitArcScalarSixCost
import Critical.TransitArcScalarSpeed

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open MeasureTheory Warm
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {s : ℝ} {V : Channels Ω} {D E D' E' : ℕ → ℝ} {d m : ℕ}

theorem Book.weaken (h : Book μ V s m D E) (hs : 0 < s) (hm : d ≤ m)
    (hd : ∀ i, 0 ≤ D' i) (he : ∀ i, 0 ≤ E' i)
    (h₁ : ∀ i, 1 ≤ i → i ≤ d → D i ≤ D' i ∧ E i ≤ E' i) :
    Book μ V s d D' E' := by
  refine ⟨hd,he,?_⟩
  intro ι _ _ h₀ hn p q
  obtain ⟨hp,hq⟩ := h.read h₀ (hn.trans hm) p q
  have hw := (width_pos hs (Fintype.card ι)).le
  obtain ⟨ha,hb⟩ := h₁ _ h₀ hn
  exact ⟨hp.trans (mul_le_mul_of_nonneg_left ha hw),hq.trans (mul_le_mul_of_nonneg_left hb hw)⟩

def crude (μ : Measure Ω) (V : Channels Ω) (s H g T : ℝ) :=
  Book μ V s 6 (fun n => H*g^n) (fun n => H*T*g^(n-1))

theorem coarse {N K g T : ℝ} (hc : SixCost N K) (hn : 1 ≤ N) (hs : 0 < s)
    (hg : 0 ≤ g) (ht : 0 ≤ T)
    (h : Book μ V s 6
      (fun n => setupCost n (K*(reach N)^4)*(reach N*g)^n)
      (fun n => (n:ℝ) * (setupCost n (K*(reach N)^4)*(reach N*T)*(reach N*g)^(n-1)))) :
    crude μ V s (Origin.root N) g T := by
  have hh : 0 ≤ Origin.root N := Real.rpow_nonneg (zero_le_one.trans hn) _
  refine h.weaken hs le_rfl (fun n => by positivity) (fun n => by positivity) ?_
  intro n h₁ h₂
  obtain ⟨hx,hy⟩ := hc n h₁ h₂
  constructor
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hy ht) (pow_nonneg hg (n-1)))
  ring

theorem crude.pairs {H g T : ℝ} (n : ℕ) :
    PairCap n (fun j => H*g^j) (fun j => H*T*g^(j-1))
      (H^2*g^(n+1)) (H^2*T*g^n) := by
  intro l m hl hm he
  constructor
  · rw [← he,pow_add]
    exact le_of_eq (by ring)
  have he' : l-1+m = n := by omega
  rw [show g^n = g^(l-1)*g^m by rw [← pow_add,he']]
  exact le_of_eq (by ring)

end Critical.Tangent.Cubic.Ordered

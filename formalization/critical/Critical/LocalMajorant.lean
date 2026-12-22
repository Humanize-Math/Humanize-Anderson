import Critical.Majorant
import Critical.RareBall

/-! Appendix T, one ball per summand, part (2). Apply the scalar result to
the norm for a Hilbert-valued X. The index measure need not be discrete. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set
set_option maxHeartbeats 1000000
variable {Ω Λ : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} {M : Measure Λ} [SFinite M]
  {p δ ε a b r : ℝ} {X R : Ω → ℝ} {Y : Λ → Ω → ℝ} {E : Set Ω}

private theorem ind_pow {f : Ω → ℝ} (hp : 2 ≤ p) (hE : MeasurableSet E)
    (hi : Integrable (fun x => f x ^ p) P) :
    Integrable (fun x => E.indicator f x ^ p) P := by
  have he : (fun x => E.indicator f x ^ p) = E.indicator (fun x => f x ^ p) := by
    funext x
    by_cases h : x ∈ E <;> simp [h, Real.zero_rpow (by linarith : p ≠ 0)]
  rw [he]
  exact hi.indicator hE

/-- Each λ has its own local inputs and its own conditional exceptional set. -/
theorem restricted [IsProbabilityMeasure P] {m : Λ → MeasurableSpace Ω}
    (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hE : MeasurableSet E)
    (hx : Measurable X) (xn : ∀ x, 0 ≤ X x) (xi : Integrable (fun x => X x^p) P)
    (hy : Measurable (Function.uncurry Y)) (yn : ∀ l x, 0 ≤ Y l x)
    (yi : ∀ l, Integrable (fun x => Y l x ^ p) P)
    (yj : ∀ l, Integrable (fun x => Y l x ^ (2*p)) P)
    (hr : Measurable R) (rn : ∀ x, 0 ≤ R x) (ri : Integrable (fun x => R x^p) P)
    (ha : Integrable (fun l => moment P p (Y l)) M)
    (hb : Integrable (fun l => moment P (2*p) (Y l)) M)
    (hA : (∫ l, moment P p (Y l) ∂M) ≤ a) (hB : (∫ l, moment P (2*p) (Y l) ∂M) ≤ b)
    (hR : moment P p R ≤ r) (h : ∀ᵐ x ∂P, X x ≤ (∫ l, Y l x ∂M) + R x)
    (hm : ∀ l, m l ≤ m₀) (hl : ∀ l, Measurable[m l] (Y l))
    (rare : ∀ l, P.real {x | δ < (P[E.indicator (fun _ => (1:ℝ)) | m l]) x} ≤ ε) :
    moment P p (E.indicator X) ≤ δ^(1/p)*a + ε^(1/(2*p))*b + r := by
  let Z := fun l => E.indicator (Y l)
  have hz : Measurable (Function.uncurry Z) := by
    have eq : Function.uncurry Z =
        (Prod.snd ⁻¹' E : Set (Λ × Ω)).indicator (Function.uncurry Y) := by
      funext z
      by_cases h' : z.2 ∈ E <;> simp [Function.uncurry,Z,h']
    rw [eq]
    exact hy.indicator (hE.preimage measurable_snd)
  have he : ∀ᵐ x ∂P, E.indicator X x ≤ (∫ l, Z l x ∂M) + R x := by
    filter_upwards [h] with x h'
    by_cases h'' : x ∈ E
    · simpa [Z,h''] using h'
    · simp [Z,h'',rn x]
  have hi := (ha.const_mul (δ^(1/p))).add (hb.const_mul (ε^(1/(2*p))))
  refine (minkowski (Y := Z) (by linarith : 1 < p) (hx.indicator hE)
    (Set.indicator_nonneg (fun x _ => xn x)) (ind_pow hp hE xi) hz
    (fun l => Set.indicator_nonneg (fun x _ => yn l x)) (fun l => ind_pow hp hE (yi l))
    hr rn ri (fun l => rare_ball_condExp (hm l) hE hp hδ
      (.of_forall (yn l)) (hl l) (yi l) (yj l) (rare l)) hi he).trans ?_
  unfold moment at ha hb
  rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
    (mul_le_mul_of_nonneg_left hB (by positivity))) hR

end Critical.Majorant

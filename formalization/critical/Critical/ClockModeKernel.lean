import Critical.ClockModeBlend

/-! Removing the observation heat from the radial and joined cubic coefficients. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 550000

def kRaw (G : KineticMatrix) (k : Grid 4) (a t : ℝ) :=
  ∫ u in (0:ℝ)..1, eRaw G k (a+u) t

def jRaw (G : KineticMatrix) (k : Grid 4) (a t : ℝ) :=
  ∫ q in (0:ℝ)..1, ∫ s in (0:ℝ)..(1/2), (q-1)*xRaw G G k (a+s*q) t

def entryRaw (G : KineticMatrix) (k : Grid 4) (a b c e t : ℝ) :=
  ∫ u in (0:ℝ)..1, ∫ w in (0:ℝ)..1, (1/(pivot b e u w)^2)*eRaw G k (ratio a b c e u w) t

theorem K_blend (G : KineticMatrix) (t a : ℝ) (k : Grid 4) :
    Blend G t k (kRaw G k a) (K G t a k) :=
  Blend.integral (F := fun u => eRaw G k (a+u)) (y := fun u => E G t (a+u) k)
    zero_le_one (by unfold eRaw arg; fun_prop) (fun _ => E_blend _ _ _ _)

theorem XK_blend (G D : KineticMatrix) (t a : ℝ) (k : Grid 4) :
    Blend G t k (fun u => axisValue D k*(u*kRaw G k a u)) (XK G D t a k) := by
  have he := Blend.integral (F := fun u => xRaw G D k (a+u)) (y := fun u => X G D t (a+u) k)
    zero_le_one (by unfold xRaw eRaw arg; fun_prop) (fun _ => X_blend G D _ _ k)
  convert he using 1
  funext u
  unfold xRaw arg kRaw axisValue
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  ring

theorem J_blend (G : KineticMatrix) (t a : ℝ) (k : Grid 4) :
    Blend G t k (jRaw G k a) (J G t a k) := by
  let f (q s x : ℝ) := (q-1)*xRaw G G k (a+s*q) x
  have he (q : ℝ) := Blend.integral
    (F := f q) (y := fun s => (q-1)*X G G t (a+s*q) k) (by norm_num : (0:ℝ) ≤ 1/2)
    (by unfold f xRaw eRaw arg; fun_prop) (fun s => (X_blend G G t (a+s*q) k).scale (q-1))
  exact Blend.integral (F := fun q x => ∫ s in (0:ℝ)..1/2, f q s x)
    (y := logSlice G t a k) zero_le_one
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => fun s => f p.1 s p.2)
      (by unfold Function.uncurry f xRaw eRaw arg; fun_prop) _ _) he

theorem entry_blend (G : KineticMatrix) (t a b c e : ℝ) (k : Grid 4) :
    Blend G t k (entryRaw G k a b c e) (entry G t a b c e k) := by
  let f (u w x : ℝ) := (1/(pivot b e u w)^2)*eRaw G k (ratio a b c e u w) x
  have h₀ (u w : ℝ) : pivot b e u w ≠ 0 := (zero_lt_one.trans_le (pivot_ge b e u w)).ne'
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.2 p.1.2) := by
    have hx : Continuous (fun p : (ℝ × ℝ) × ℝ => pivot b e p.1.1 p.2) := by
      unfold pivot; fun_prop
    have ho : Continuous (fun p : (ℝ × ℝ) × ℝ => outer a b c e p.1.1 p.2) := by
      unfold outer; fun_prop
    unfold f eRaw ratio arg
    fun_prop (disch := intros; first | exact h₀ _ _ | exact pow_ne_zero _ (h₀ _ _))
  have hd (u : ℝ) : Continuous (fun p : ℝ × ℝ => f u p.1 p.2) := hc.comp
    (by fun_prop : Continuous (fun p : ℝ × ℝ => ((u,p.2),p.1)))
  have he (u : ℝ) := Blend.integral
    (F := f u) (y := fun w => mode G t a b c e u w k) zero_le_one (hd u)
    (fun w => (E_blend G t (ratio a b c e u w) k).scale (1/(pivot b e u w)^2))
  exact Blend.integral (F := fun u x => ∫ w in (0:ℝ)..1, f u w x)
    (y := fun u => ∫ w in (0:ℝ)..1, mode G t a b c e u w k) zero_le_one
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => fun w => f p.1 w p.2) hc _ _) he

end Critical.TwoLoop.Quadrature


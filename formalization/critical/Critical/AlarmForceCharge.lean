import Critical.AlarmForceFactor

/-! Local connected costs. Product errors are controlled before the two
pairings are added, so no independence approximation on a diagonal is used. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass
open scoped Classical
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {X Y U V : Z → ℂ} {A B C D T : ℝ} {a b c d : ℂ}

structure ThirdCharge (μ : Measure Z) (X Y U : Z → ℂ) (T : ℝ) : Prop where
  joint : ‖uvOrderedCumulant μ ![X,Y,U]‖ ≤ T
  fst : ‖∫ z, X z ∂μ‖ * ‖uvOrderedCumulant μ ![Y,U]‖ ≤ T
  snd : ‖uvOrderedCumulant μ ![X,U]‖ * ‖∫ z, Y z ∂μ‖ ≤ T

def pairError (x y a b : ℂ) := ‖x-a‖*‖y‖ + ‖a‖*‖y-b‖

theorem pair_le (x y a b : ℂ) : ‖x*y-a*b‖ ≤ pairError x y a b := by
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,pairError])

structure FourthCharge (μ : Measure Z) (X Y U V : Z → ℂ) (a b c d : ℂ) (T : ℝ) : Prop where
  joint : ‖uvOrderedCumulant μ ![X,Y,U,V]‖ ≤ T
  fst : ‖∫ z, X z ∂μ‖ * ‖uvOrderedCumulant μ ![Y,U,V]‖ ≤ T
  snd : ‖uvOrderedCumulant μ ![X,U,V]‖ * ‖∫ z, Y z ∂μ‖ ≤ T
  direct : pairError (uvOrderedCumulant μ ![X,U]) (uvOrderedCumulant μ ![Y,V]) a b ≤ T
  cross : pairError (uvOrderedCumulant μ ![X,V]) (uvOrderedCumulant μ ![Y,U]) c d ≤ T

theorem ThirdCharge.bound (h : ThirdCharge μ X Y U T)
    (x : CBound X A) (y : CBound Y B) (u : CBound U C) :
    ‖covariance μ (X*Y) U‖ ≤ 3*T := by
  rw [split_two μ x y u]
  rw [show 3*T = T+T+T by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h.joint ?_)) ?_)
  · rw [norm_mul]
    exact h.fst
  · rw [norm_mul]
    exact h.snd

theorem FourthCharge.bound (h : FourthCharge μ X Y U V a b c d T)
    (x : CBound X A) (y : CBound Y B) (u : CBound U C) (v : CBound V D)
    (hu : (∫ z, U z ∂μ) = 0) (hv : (∫ z, V z ∂μ) = 0) :
    ‖covariance μ (X*Y) (U*V) - (a*b+c*d)‖ ≤ 5*T := by
  rw [split_four x y u v hu hv,show ∀ x y z : ℂ, x + y + z - (a*b+c*d) =
    x + (y-a*b) + (z-c*d) from fun _ _ _ => by ring]
  have h₁ := (pair_le _ _ _ _).trans h.direct
  have h₂ := (pair_le _ _ _ _).trans h.cross
  have h₃ : ‖(∫ z, X z ∂μ)*uvOrderedCumulant μ ![Y,U,V]‖ ≤ T := by
    rw [norm_mul]
    exact h.fst
  have h₄ : ‖uvOrderedCumulant μ ![X,U,V]*(∫ z, Y z ∂μ)‖ ≤ T := by
    rw [norm_mul]
    exact h.snd
  have h₅ {x y : ℂ} {M N : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ N) : ‖x+y‖ ≤ M+N :=
    (norm_add_le _ _).trans (add_le_add hx hy)
  exact (h₅ (h₅ (h₅ (h₅ h.joint h₃) h₄) h₁) h₂).trans_eq (by ring)

end Critical.Shield.Alarm.Mass.Force

import Critical.MeterReading
import Critical.LocalMask
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance pickerOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
variable {A B : Hamiltonian} {y : UnitTorus} {R t δ : ℝ} {a : RealAxis.HeatSymbol}
    {Q Q' : UnitTorusDomain → ℝ}

private theorem choose_congruent {E : Type} {p q : E → Prop} (hp : ∃ x, p x)
    (hq : ∃ x, q x) (h : p = q) : hp.choose = hq.choose := by subst q; rfl

theorem AgreeOn.derivative (h : AgreeOn A B y R)
    (ht : 0 < t) (hd : 0 < δ)
    (ha : Screen.Lower a (Screen.form A) t δ)
    (hb : Screen.Lower a (Screen.form B) t δ)
    (he : ∀ f, Screen.Supported f (testing R y) → Q f = Q' f) (p : UnitTorusL2) :
    Local.derivative a A t δ (testing R y) p Q =
      Local.derivative a B t δ (testing R y) p Q' := by
  have hv : Local.values a A t (testing R y) p = Local.values a B t (testing R y) p := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,by rw [Local.trial,Local.trial,h.level a t u hu]⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,by rw [Local.trial,Local.trial,h.level a t u hu]⟩
  have hm : Local.Maximizing a A t (testing R y) p =
      Local.Maximizing a B t (testing R y) p := by
    funext u
    apply propext
    unfold Local.Maximizing Local.value
    rw [hv]
    by_cases hs : ∀ n : ℕ, Screen.Supported (u n) (testing R y)
    · rw [show (fun n => Local.trial a A t p (u n)) =
        (fun n => Local.trial a B t p (u n)) by
          funext n
          rw [Local.trial,Local.trial,h.level a t _ (hs n)]]
    simp [hs]
  let S := testing R y
  have hc := choose_congruent (Local.maximizing S p ht hd ha)
    (Local.maximizing S p ht hd hb) hm
  rw [Local.derivative,Local.derivative,dif_pos ⟨ht,hd,ha⟩,dif_pos ⟨ht,hd,hb⟩,hc]
  have hq : (fun n => -Q ((Local.maximizing S p ht hd hb).choose n)) =
      (fun n => -Q' ((Local.maximizing S p ht hd hb).choose n)) := by
    funext n
    rw [he _ ((Local.maximizing S p ht hd hb).choose_spec.1 n)]
  rw [hq]
end Critical.Shield
end

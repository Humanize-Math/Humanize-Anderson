import Critical.OriginColumns
import Critical.PivotMicroscopic

/-! Initial data in the four coordinates of (T:trial). The arguments e
and B keep the error and the loss separate even when specializing them. -/
noncomputable section
namespace Critical.Tangent.Origin
open Match
set_option maxHeartbeats 510000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b C g M e B : ℝ} {T : Readings E}

def initialData (T : Readings E) (a b C g M e B : ℝ) : Prop :=
  ∀ (l μ t : ℝ) (u : E),
    let v : Velocity E := (l,l*a+μ,l*b+g*t,u)
    let P := |μ|+|t|+‖u‖
    let D := |l| *M+P
    T.D 0 v ≤ C*D ∧ |T.m 0 v + μ| ≤ e*P ∧
    ‖T.z 0 v-u‖ + T.F 0 v ≤ B*g*(|l| *M)+e*P ∧
    T.U 0 v ≤ B*g^3*D ∧
    |T.b 0 v - g*t| ≤ e*g*|t| + C*g^2*(|μ|+‖u‖)

theorem initialData_of_trial
    (hm : T.m 0 (1,a,b,0) = 0) (hv : T.b 0 (1,a,b,0) = 0)
    (hs : Partials (T.m 0) (T.b 0) C g e)
    (hd : ∀ x, T.D 0 (trial a b g x) ≤ C * Readings.size M x)
    (hf : ∀ x, meanCost T (trial a b g x) ≤
      B*g*(|x.1| *M)+e*expense x.2.1 x.2.2.1 ‖x.2.2.2‖)
    (hu : ∀ x, T.U 0 (trial a b g x) ≤ B*g^3*Readings.size M x) :
    initialData T a b C g M e B := by
  intro l μ t u
  let x : Velocity E := (l,μ,t,u)
  have he : trial a b g x = (l,l*a+μ,l*b+g*t,u) := by
    simp [trial,x,mul_comm]
  have h₁ := hs.initial_mass hm l (μ,t,u)
  have h₂ := hs.initial_variance hv l (μ,t,u)
  have h₃ := hd x
  have h₄ := hf x
  have h₅ := hu x
  dsimp only [x] at he h₁ h₂ h₃ h₄ h₅
  simp only [he,meanCost,Readings.size,expense,abs_norm] at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₃,h₁,h₄,h₅,h₂⟩

theorem initialData_of_columns
    (hm : T.m 0 (1,a,b,0) = 0) (hv : T.b 0 (1,a,b,0) = 0)
    (hs : Partials (T.m 0) (T.b 0) C g e)
    (hd : Columns (T.D 0) a b g (C*M) C)
    (hf : Columns (meanCost T) a b g (B*g*M) e)
    (hu : Columns (T.U 0) a b g (B*g^3*M) (B*g^3)) :
    initialData T a b C g M e B :=
  initialData_of_trial hm hv hs hd.size (fun x => (hf.eval x).trans_eq (by ring)) hu.size

theorem initialData_of_readings {p : Budget}
    (hm : T.m 0 (1,a,b,0) = 0) (hv : T.b 0 (1,a,b,0) = 0)
    (h : T.Initial p M a b) :
    initialData T a b p.C p.g M p.ε p.A :=
  initialData_of_trial hm hv h.partials h.point h.mean h.cubic

end Critical.Tangent.Origin

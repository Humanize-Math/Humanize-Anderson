import Critical.OriginTouchIndependent
import Critical.OriginTouchPair

noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : Cutoff) {j : ℕ} {ε : ℕ → ℝ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))


open Trajectory.FirstContact.Outer.Residual

def append (u : Tape j) (v : FieldSample) : Tape (j+1) := Fin.cons v u

def back (u : Tape (j+1)) : Tape j := fun l => u l.succ

def front (u : Tape (j+1)) : Tape j := fun _ => u 0

def merge (u : ℕ → Tape j) : Tape (j+1) := append (u 0) (u 1 0)

theorem back_meas : Measurable (back (j:=j)) :=
  measurable_pi_lambda _ fun l => measurable_pi_apply l.succ

theorem front_meas : Measurable (front (j:=j)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply 0

theorem merge_meas : Measurable (merge (j:=j)) := by
  refine measurable_pi_lambda _ ?_
  intro l
  cases l using Fin.cases with
  | zero =>
    change Measurable (fun u : ℕ → Tape j => u 1 0)
    exact (measurable_pi_apply 0).comp (measurable_pi_apply 1)
  | succ k =>
    simp only [merge,append,Fin.cons_succ]
    exact (measurable_pi_apply k).comp (measurable_pi_apply 0)

open Alarm

theorem merge_patch (x : UnitTorus) (R ρ : ℝ) (u : ℕ → Tape j) :
    merge (patch x R ρ u) = Alarm.splice x R ρ (merge u) := by
  funext l
  cases l using Fin.cases with
  | zero => rfl
  | succ k => simp only [merge,append,Fin.cons_succ,patch,Alarm.splice]

def jointTape (j : ℕ) (z : ℕ → Ω) : Tape (j+1) :=
  merge (mixed W (fun n => if n=0 then φ else ψ) m r (fun _ => i) j z)

theorem joint_meas (j : ℕ) : Measurable (jointTape W φ ψ m r i j) :=
  merge_meas.comp (mixed_meas _ _ _ _ _ _)

theorem back_joint (z : ℕ → Ω) :
    back (jointTape W φ ψ m r i j z) = m.restoredTape W φ i r j z := by
  funext k
  simp [back,jointTape,merge,append,mixed]

theorem front_joint (z : ℕ → Ω) :
    front (jointTape W φ ψ m r i j z) 0 = m.restoredTape W ψ i r j z 0 := rfl

theorem joint_separate (hj : j < r.k) (hφ : m.padding φ i r j ≤ D)
    (hψ : m.padding ψ i r j ≤ D) :
    SeparateTape (Seed.product P) (jointTape W φ ψ m r i j) D := by
  intro R x y hr hu hxy F G hF hG
  let ξ (n : ℕ) := if n=0 then φ else ψ
  let T := mixed W ξ m r (fun _ => i) j
  have hh : ∀ n, m.padding (ξ n) i r j ≤ D := by
    intro n;unfold ξ;split <;> assumption
  have hi := patched_mixed_independent W ξ m r (fun _ => i) hj x y
    (R:=12*R) (by positivity) hr hh (by linarith only [hu,hxy,hr])
  have he (f : Tape (j+1) → ℂ) (z) :
      patched (jointTape W φ ψ m r i j) z R f =
        (f ∘ merge) ∘ (patch z (12*R) R ∘ T) := by
    funext u
    simp only [patched,Function.comp_apply,merge_patch]
    rfl
  rw [he,he]
  exact hi.comp (hF.comp merge_meas) (hG.comp merge_meas)

end Critical.Shield.Method.Paths

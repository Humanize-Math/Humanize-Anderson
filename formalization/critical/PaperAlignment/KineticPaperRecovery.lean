import PaperAlignment.KineticBefore

/-! The retained levels for the actual samples of the selection lemma. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance actualArcBoundSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}


open Critical.Form.Units
variable {b : ThermalChoice W φ v H p X} {a : b.Spatial} {z : ℕ → ℕ → Ω}

variable {ι : ℕ → ℕ} {s : Ratio}

namespace Recovery

variable {u : ℕ → UnitTorusDomain} {C M : ℝ} {e : EuclideanRealL2}
  {x : ℕ → ℝ} {hx : ∀ n, x n ∈ (b.records (a.ξ n)).p.r.arc ((b.records (a.ξ n)).j+1)}

abbrev onArc (a : b.Spatial) (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (x : ℕ → ℝ) (n : ℕ) :=
  let v := sample a ι n
  ArcRead.window v.p (v.j+1) (x (ι n)) v.site.z (input a z ι n)

/-- T:recover on the subsequence of T:sel. Only a fixed energy upper
bound is needed, with no restriction on the price or the potential. -/
theorem T_recover (o : ArcOutput b a z ι s x hx)
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1)
    (hr : ∀ n, unitTorusL2Conjugation (u n) = u n)
    (hs : ∀ᶠ n in atTop, Screen.Supported (u n)
      (Shield.testing (Real.exp (x (ι n))*M) (sample a ι n).site.z))
    (hw : ∀ f, Tendsto (fun n => ⟪f,(onArc a z ι x n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,e⟫_ℝ))
    (hC : ∀ᶠ n in atTop, energy (onArc a z ι x n) (u n) ≤ C) :
    Mark.scalarJ b.x b.M * ‖e‖^2 = 1 := by
  refine arbitrary_window (M := M) o.past o.mono (onArc a z ι x) ?_ (fun _ => rfl) ?_
    hu hr ?_ hw hC
  · intro n
    change Real.exp (x (ι n))^2 = (s.r n)^2 * (sample a ι n).time
    rw [← o.scaled n,mul_pow,Visit.radius,Real.sq_sqrt
      (show 0 ≤ (sample a ι n).time from ((sample a ι n).p.r.pos _).le)]
  · intro n f
    exact actual_increase (reference a ι n) (Nat.le_succ _) (sample a ι n).inside (input a z ι n) f
  · filter_upwards [hs] with n hn
    change Screen.Supported (u n)
      (Shield.testing (Real.sqrt (Real.exp (x (ι n))^2)*M) (sample a ι n).site.z)
    rwa [Real.sqrt_sq (Real.exp_pos _).le]

#print axioms T_recover
#print axioms before_insertion

end Recovery
end Critical.Shield.Alarm.Selection

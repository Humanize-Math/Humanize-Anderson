import PaperAlignment.KineticSelectedRecovery

/-! The retained levels for the actual samples of the selection lemma. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance actualBoundSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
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

def energy (w : Window) (v : UnitTorusDomain) :=
  w.t * Screen.level w.a (Screen.form w.A) w.t v

omit ζ₀ in
private theorem same_view (u v : Window) (ht : u.t = v.t) (hz : u.z = v.z) :
    u.view = v.view := by
  cases u
  cases v
  simp only at ht hz
  subst_vars
  rfl

/-- The measuring window can include positive changes after the last
retained test. This covers the closed arc following an insertion. -/
theorem arbitrary_window (o : MovingHistory b a z ι s) (hi : StrictMono ι)
    (w : ℕ → Window) (ht : ∀ n, (w n).t = (chartAt a z ι s n).t)
    (hz : ∀ n, (w n).z = (chartAt a z ι s n).z)
    (ho : ∀ n f, Screen.form (chartAt a z ι s n).A f ≤ Screen.form (w n).A f)
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1)
    (hr : ∀ n, unitTorusL2Conjugation (u n) = u n)
    (hs : ∀ᶠ n in atTop, Screen.Supported (u n)
      (Shield.testing (Real.sqrt (w n).t*M) (w n).z))
    (hw : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,e⟫_ℝ))
    (hC : ∀ᶠ n in atTop, energy (w n) (u n) ≤ C) :
    Mark.scalarJ b.x b.M * ‖e‖^2 = 1 := by
  refine selected (C := C) (M := M) o hi hu hr ?_ ?_ ?_
  · simpa only [ht,hz] using hs
  · intro f
    refine (hw f).congr' (.of_forall fun n => ?_)
    rw [same_view _ _ (ht n) (hz n)]
  filter_upwards [hC] with n hn
  have ha := ho n (u n)
  have hc := Screen.corr_pos (w n).a (w n).pos (u n)
  have hle : Screen.form (chartAt a z ι s n).A (u n) ≤
      Screen.level (w n).a (Screen.form (w n).A) (w n).t (u n) :=
    ha.trans (le_add_of_nonneg_right hc)
  rw [←ht n]
  exact (mul_le_mul_of_nonneg_left hle (w n).pos.le).trans hn

def original : Ratio :=
  ⟨fun _ => 1,fun _ => ⟨le_rfl,by norm_num⟩,1,⟨le_rfl,by norm_num⟩,tendsto_const_nhds⟩

abbrev before (a : b.Spatial) (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (n : ℕ) :=
  (sample a ι n).site.window (input a z ι n)

theorem before_insertion (o : SourceLimits b a z) (hi : StrictMono ι)
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1)
    (hr : ∀ n, unitTorusL2Conjugation (u n) = u n)
    (hs : ∀ᶠ n in atTop, Screen.Supported (u n)
      (Shield.testing ((sample a ι n).radius*M) (sample a ι n).site.z))
    (hw : ∀ f, Tendsto (fun n => ⟪f,(before a z ι n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,e⟫_ℝ))
    (hC : ∀ᶠ n in atTop, energy (before a z ι n) (u n) ≤ C) :
    Mark.scalarJ b.x b.M * ‖e‖^2 = 1 := by
  refine arbitrary_window (M := M) (o.history hi original) hi (before a z ι) ?_
    (fun n => rfl) (fun n f => le_rfl) hu hr hs hw hC
  intro n
  change _ = (1:ℝ)^2 * (before a z ι n).t
  rw [one_pow,one_mul]

end Recovery
end Critical.Shield.Alarm.Selection

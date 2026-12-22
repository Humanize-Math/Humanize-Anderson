import PaperAlignment.KineticSelectedLevels
import PaperAlignment.KineticSupported

/-! The retained levels for the actual samples of the selection lemma. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance selectedBoundSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem reference (a : b.Spatial) (ι : ℕ → ℕ) (n : ℕ) :
    (sample a ι n).p.Origin W φ (L+1) B := (sample a ι n).allowed

theorem period (a : b.Spatial) (z : ℕ → ℕ → Ω) (s : Ratio) (hi : StrictMono ι) :
    Tendsto (fun n => (chartAt a z ι s n).L) atTop atTop := by
  have hl : Tendsto (length (sample a ι)) atTop atTop :=
    b.selected.sparse.large.comp (a.mono.comp hi).tendsto_atTop
  have hr := Visit.period hl (fun n => (reference a ι n).high)
  refine tendsto_atTop_mono (fun n => ?_) (hr.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  change 1/2 * (1/(sample a ι n).radius) ≤ (Real.sqrt ((s.r n)^2*(sample a ι n).time))⁻¹
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (s.positive n).le,one_div,one_div,mul_inv]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by norm_num : (0:ℝ) < 2) (s.positive n)).2 (s.each n).2) (inv_nonneg.mpr (sample a ι n).radius_pos.le)

variable {u : ℕ → UnitTorusDomain} {C M : ℝ} {e : EuclideanRealL2}

theorem selected (o : MovingHistory b a z ι s) (hi : StrictMono ι)
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1)
    (hr : ∀ n, unitTorusL2Conjugation (u n) = u n)
    (hs : ∀ᶠ n in atTop, Screen.Supported (u n)
      (Shield.testing (Real.sqrt (chartAt a z ι s n).t*M) (chartAt a z ι s n).z))
    (hw : ∀ f, Tendsto (fun n => ⟪f,(chartAt a z ι s n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,e⟫_ℝ))
    (hC : ∀ᶠ n in atTop, (chartAt a z ι s n).t *
      Screen.form (chartAt a z ι s n).A (u n) ≤ C) :
    Mark.scalarJ b.x b.M * ‖e‖^2 = 1 := by
  have h := supported_tight (period a z s hi) hu hr hs hw
  choose A hg _ ha using fun n => (reference a ι n).reference 0
  obtain ⟨l⟩ := Direct.exists_list
  have hc : 0 ≤ Mark.scalarJ b.x b.M := b.tests.d.nonnegative.trans_eq b.tests.scalar
  exact History.recover_bounded (x := history o) h hg ha hu hC
    (mul_pos (by norm_num) q.setup.pos) l ζ₀.pos.le hc (fun i => marked o _) (fun i => light o _)

end Recovery
end Critical.Shield.Alarm.Selection

import Critical.MaskReading
import Critical.MaskRayleigh
import Critical.MaskConvolution

/-! The two local decisions on a common pre-insertion sample.
The probes may vary with the squared radius. Only the center is
translated when making all tests at this radius. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

structure Probes where
  m : ℕ
  [nonempty : NeZero m]
  p : Fin m → UnitTorus → UnitTorusL2
  measurable : ∀ i, Measurable (p i)

attribute [instance] Probes.nonempty

variable {Z : Type} [MeasurableSpace Z] (v : Probes) (b : Sample Z)
  (a : RealAxis.HeatSymbol) (t w R H δ : ℝ)

def Probes.run (ω : Z) (y : UnitTorus) :=
  score (fun i => Local.reading a (b.A ω) t (testing R y) (v.p i y))

theorem Probes.run_measurable :
    Measurable (Function.uncurry (v.run b a t R)) :=
  score_smooth.continuous.measurable.comp
    (measurable_pi_lambda _ fun i => Local.measurable b a t R _ (v.measurable i))

theorem Probes.detect {ω : Z} {y : UnitTorus} (h : H < v.run b a t R ω y) :
    ∃ i, H < Local.reading a (b.A ω) t (testing R y) (v.p i y) := by
  by_contra! hle
  exact not_le_of_gt h (score_upper _ hle)

theorem Probes.test {ω : Z} {y : UnitTorus} (i : Fin v.m) :
    Local.reading a (b.A ω) t (testing R y) (v.p i y) - 1 ≤ v.run b a t R ω y :=
  score_lower (fun k => Local.reading a (b.A ω) t (testing R y) (v.p k y)) i

def Probes.choice {t : ℝ} (ht : 0 < t) (w R H δ : ℝ) : Choice Z where
  F ω y := decision H δ (v.run b a t R ω y)
    (Screen.rayleigh a (Screen.form (b.A ω)) t (testing w y))
  measurable := by
    have hu := (first_smooth H).continuous.measurable.comp (v.run_measurable b a t R)
    have hv := (second_smooth δ).continuous.measurable.comp (rayleigh_measurable b a ht w)
    exact hu.add ((measurable_const.sub hu).mul hv)
  range _ _ := decision_range _ _ _ _

theorem Probes.choice_support {t H δ : ℝ} (ht : 0 < t) (hH : 0 < H) (hd : 0 < δ)
    {ω : Z} {y : UnitTorus} (h : (v.choice b a ht w R H δ).F ω y ≠ 0) :
    (∃ i, H < Local.reading a (b.A ω) t (testing R y) (v.p i y)) ∨
    Screen.rayleigh a (Screen.form (b.A ω)) t (testing w y) < 6*δ := by
  rcases le_or_gt (v.run b a t R ω y) H with he | he
  · exact Or.inr (lt_of_not_ge (fun hh => h (decision_zero hH hd he hh)))
  · exact Or.inl (v.detect b a t R H he)

end Critical.Shield

import Critical.ShortFeatureSum

/-! The leading spatial density of the third cumulant. Its definition
uses all six assignments of the original unsmoothed endpoints. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


theorem six_join {F : Triple Ends → ℝ} (hf : Slot F) (s : Ends) :
    (heatPair hw).six F s = ∫ p, F p * sixWeight w s p ∂tripleLaw := by
  have hi (a b c : Ends) : Integrable (fun p => F p * assignment w a b c p) tripleLaw :=
    hf.int (assignment_slot hw (measurable_const (a := a)) (measurable_const (a := b))
      (measurable_const (a := c)) measurable_id).finite
  have plus {f g : Triple Ends → ℝ} (hf : Integrable f tripleLaw) (hg : Integrable g tripleLaw) :
      Integrable (fun p => f p + g p) tripleLaw := hf.add hg
  simp only [Legs.six,assignment_join,sixWeight,mul_add]
  rw [← integral_add (hi _ _ _) (hi _ _ _),
    ← integral_add (plus (hi _ _ _) (hi _ _ _)) (hi _ _ _),
    ← integral_add (plus (plus (hi _ _ _) (hi _ _ _)) (hi _ _ _)) (hi _ _ _),
    ← integral_add (plus (plus (plus (hi _ _ _) (hi _ _ _)) (hi _ _ _)) (hi _ _ _)) (hi _ _ _),
    ← integral_add (plus (plus (plus (plus (hi _ _ _) (hi _ _ _)) (hi _ _ _)) (hi _ _ _))
      (hi _ _ _)) (hi _ _ _)]

def leadingDensity (p : Triple Ends) := ∫ s, sixWeight w s p ∂green hw z

theorem leading_integrable : Integrable (leadingDensity hw z) tripleLaw := by
  letI := finite_green hw z
  exact ((six_slot hw).finite (m := (green hw z).prod tripleLaw)).integral_prod_right

theorem leading_action {F : Triple Ends → ℝ} (hf : Slot F) :
    (∫ p, F p * leadingDensity hw z p ∂tripleLaw) =
      ∫ s, (heatPair hw).six F s ∂green hw z := by
  letI := finite_green hw z
  have hh : Slot (fun p : Ends × Triple Ends => F p.2) := by
    obtain ⟨C,h⟩ := hf.bound
    exact ⟨hf.meas.comp measurable_snd,C,fun p => h p.2⟩
  have hi : Integrable (Function.uncurry (fun s p => F p * sixWeight w s p))
      ((green hw z).prod tripleLaw) := hh.int (six_slot hw).finite
  simp_rw [six_join hw hf]
  rw [integral_integral_swap hi]
  simp only [leadingDensity,integral_const_mul]

end Critical.ShortTest.HeatVectors

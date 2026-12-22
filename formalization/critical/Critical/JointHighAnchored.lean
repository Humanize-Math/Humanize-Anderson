import Critical.JointHighCosts
import Critical.AlarmFluxRaw

/-! Identification of the physical vectors at both ends of each
tested increment. The origin may move with the sample size. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Classical
open scoped ComplexConjugate

def credit (b : Look Ω m) := if b.Late then radiusTime b.fine/16 else 0

theorem credit_nonneg (b : Look Ω m) : 0 ≤ b.credit := by
  unfold credit
  split
  · exact (Mass.Force.peeling _).le
  · exact le_rfl

theorem credit_spent (b : Look Ω m) : b.spent = b.credit / radiusTime b.x := by
  unfold spent credit
  split <;> simp

def translated (b : Look Ω m) (n : ℕ) (f : Endpoint) :=
  torusTranslationIsometry b.u ((((Real.exp b.x)⁻¹:ℝ):ℂ) •
    torusFourierHeat b.credit b.credit_nonneg (unitCoarseTestL2 (f.window (Real.exp_pos b.x) n)))

theorem physical_input (b : Look Ω m) (j : ℕ) (ω : Space Ω) (f : Endpoint) (n : ℕ)
    (hs : tsupport f.f ⊆ rareCenteredOpenCell (1/Real.exp b.x))
    (h : 1/8*b.pastTime j = b.credit+radiusTime b.x*f.t n) :
    b.input j ω f.test = b.translated n f := by
  have he := Flux.dilate b.u (Real.exp_pos b.x) f hs n (by norm_num : (0:ℝ) < 1/8)
    (show 0 < b.pastTime j from b.a.r.pos _) b.credit_nonneg h
  letI : Fact (0 < (1:ℝ)/Real.exp b.x) := ⟨one_div_pos.mpr (Real.exp_pos _)⟩
  have hv : (b.window ω).view = chart b.u (1/Real.exp b.x) := by
    unfold Window.view
    congr 1
    rw [length_eq,one_div]
  rw [input,hv]
  exact he

theorem translated_late (b : Look Ω m) (n : ℕ) (f : Endpoint) (h : b.Late) :
    torusTranslationIsometry b.u (b.vector n f) = ((Real.exp b.x):ℂ) • b.translated n f := by
  have hc : torusFourierHeat (L := 1) b.credit b.credit_nonneg =
      torusFourierHeat (radiusTime b.fine/16) (Mass.Force.peeling b.fine).le := by
    congr 1
    exact if_pos h
  rw [translated,hc,map_smul,smul_smul,← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.exp_pos _).ne',Complex.ofReal_one,one_smul]
  rfl

theorem translated_initial (b : Look Ω m) (n : ℕ) (f : Endpoint) (h : ¬ b.Late) :
    b.translated n f =
      torusTranslationIsometry b.u ((((Real.exp b.x)⁻¹:ℝ):ℂ) •
        unitCoarseTestL2 (f.window (Real.exp_pos b.x) n)) := by
  have hc : torusFourierHeat (L := 1) b.credit b.credit_nonneg =
      torusFourierHeat 0 le_rfl := by
    congr 1
    exact if_neg h
  rw [translated,hc,← unitCoarseTestL2_residualHeatTest]
  simp [unitCoarseResidualHeatTest]

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem inputs (j R i : ℕ) :
    ∀ᶠ n in atTop, ∀ ω : Space Ω, (v n).input j ω (d.asLp R i) =
      (v n).translated n (a.endpoint d j R i) := by
  have hp := large_period a.valid a.large
  filter_upwards [eventually_compactSupport_subset_rareCenteredOpenCell hp (d.compact R i),
    a.width_ok j] with n hn hw
  intro ω
  apply physical_input (v n) j ω (a.endpoint d j R i) n hn
  have ht := Mass.pos (v n).x
  change _ = _ + _ * (v n).width j
  rw [hw,balance,credit_spent]
  field_simp
  ring

end Journey
end PointCut.Look
end Critical.Shield.Method

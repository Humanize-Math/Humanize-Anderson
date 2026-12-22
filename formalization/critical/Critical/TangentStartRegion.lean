import Critical.TangentStartTest

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartRegionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartRegionTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)






variable {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {T : Ω → Op}
  {α ℓ : ℝ}
open Shield.Alarm Residual.Touch


open Modulation


variable {F : Ω → Op} {x x' : UnitTorus}

open Shield.Alarm Residual

/-- The probability and geometric portion of a single charge. -/
def Remote (P : ProbabilityMeasure Ω) (T : Ω → Op) (n : ℕ) (u R : ℝ) :=
  ∀ x : UnitTorus, ∃ U : Set Ω, MeasurableSet U ∧ (P : Measure Ω).real U ≤ u^n ∧
    ∀ z ∉ U, ∀ f, Inside f x (R/4) → T z f = 0

def Patch (L : Ω → H) (C R η : ℝ) (x : UnitTorus) :=
  ∀ z, ‖L z‖ ≤ C ∧ ‖L z - cut x R (L z)‖ ≤ η

variable {L : Ω → H} {n : ℕ} {u η R : ℝ}

theorem Remote.fixed (h : Remote P T 512 u R) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hη : 0 ≤ η) (hd : 0 ≤ D) (hw : ∀ z, y.S*‖T z‖ ≤ D)
    (he : Patch L C R η x) :
    Major P E 512 (fun z => y.S*‖T z (L z)‖) (D*(C*u+η)) := by
  obtain ⟨U,hm,hq,h₀⟩ := h x
  refine ((event_bound (by decide : 0 < 512) hm hu hq hc hη).scale hd).mono le_rfl
    (.of_forall fun z => ?_)
  exact charge _ y.positive hη (hw z) (he z).1 (he z).2 (h₀ z)

theorem Remote.random (h : Remote P T 256 u R) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hη : 0 ≤ η) (hw : Major P E 256 (fun z => y.S*‖T z‖) D)
    (he : Patch L C R η x) :
    Major P E 128 (fun z => y.S*‖T z (L z)‖) (D*(C*u+η)) := by
  obtain ⟨U,hm,hq,h₀⟩ := h x
  have hh := event_bound (P := P) (E := E) (by decide : 0 < 256) hm hu hq hc hη
  refine (hw.product hh (event_nn U hc hη)).mono le_rfl (.of_forall fun z => ?_)
  exact charge _ y.positive hη le_rfl (he z).1 (he z).2 (h₀ z)

theorem Remote.paid (h : Remote P T 256 u R) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hη : 0 ≤ η) (hw : Major P E 256 (fun z => y.S*‖T z‖) D)
    (he : ∀ x, Patch (resolved y x) C R η x) (hy : Regular y C) :
    Test P E y T (C*(D*(C*u+η))) :=
  hy.test fun x => h.random hu hc hη hw (he x)

end Critical.Trajectory.FirstContact.Outer.Start

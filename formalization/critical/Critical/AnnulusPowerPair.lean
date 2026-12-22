import Critical.AnnulusPowerEnd

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {o : Optic Z β} {H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}


theorem Bounds16.merge {p' : ℕ → UnitTorus → ℝ}
    (h : Bounds16 o F U E p t n k A B C R L δ)
    (h' : Bounds16 o F U E p' t n k A B C R L δ) :
    Bounds16 o F U E (fun i x => min (p i x) (p' i x)) t n k A B C R L δ := by
  refine ⟨h.limit,h.error,h.smooth,h.first,h.cap,h.loss,h.small,h.start,h.monotone,h.field,
    h.extra,h.cont,h.growth,h.main,?_,?_,h.tail⟩
  · intro j x
    exact ⟨le_min (h.price j x).1 (h'.price j x).1,(min_le_left _ _).trans (h.price j x).2⟩
  intro i hi hl x
  rcases le_total (p i x) (p' i x) with hle|hle
  · rw [min_eq_left hle]
    exact h.change i hi hl x
  · rw [min_eq_right hle]
    exact h'.change i hi hl x

end Critical.Shield.Spatial.Quartic

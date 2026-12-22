import PaperAlignment.SecantSchedule

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



open TwoLoop.Return.Difference

theorem ten_entry (f : Grid 4 → ℝ) (i j : Fin 4) :
    Meter.ten f (Trajectory.Body.index i j) = TwoLoop.Physical.matrix f i j := by
  let k := Trajectory.Body.index i j
  let a := (locate k).choose
  let b := (locate k).choose_spec.choose
  have he : Trajectory.Body.index a b = Trajectory.Body.index i j :=
    (locate k).choose_spec.choose_spec
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  have he' : (⟨(min a b,max a b),min_le_max⟩ : Record.Upper) =
      (⟨(min i j,max i j),min_le_max⟩ : Record.Upper) := e.injective he
  have hc : ∀ i j, TwoLoop.Physical.diff f i j = TwoLoop.Physical.diff f j i := by
    intro x y
    have hm : direction x y = direction y x := by
      by_cases h : x = y
      · rw [h]
      simp only [direction,if_neg h,if_neg (Ne.symm h),add_comm]
    simp only [TwoLoop.Physical.diff,hm]
  have hw (i j : Fin 4) : extract (TwoLoop.Physical.diff f) i j =
      extract (TwoLoop.Physical.diff f) (min i j) (max i j) := by
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij,max_eq_right hij]
    rw [min_eq_right hij,max_eq_left hij]
    exact extract_symmetric _ hc _ _
  have hab : (min a b,max a b) = (min i j,max i j) := congrArg Subtype.val he'
  change extract (TwoLoop.Physical.diff f) a b = extract (TwoLoop.Physical.diff f) i j
  rw [hw a b,hw i j,(Prod.mk.inj hab).1,(Prod.mk.inj hab).2]

theorem matrix_entries (b : State) (f : Grid 4 → ℝ) :
    G (0,0,kinetic b + Meter.ten f) = G b + TwoLoop.Physical.matrix f := by
  ext i j
  simp only [G,Matrix.of_apply,Matrix.add_apply,Pi.add_apply,ten_entry,← add_assoc]
  rfl

theorem scale_reading {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (d : Sample Z) (t : ℝ) (b : State) (hn : 0 < N) :
    N • Meter.coordinates (Meter.reading μ N (radiusTime t) d (kinetic b)) =
      Secant.normalize N (Frozen.measuredClock μ d t b) (entries (Frozen.measuredMatrix μ d t b)) := by
  let f := Frozen.measured μ d t b
  let x := kinetic b + Meter.ten f
  have hg : G (0,0,x) = Frozen.measuredMatrix μ d t b := matrix_entries b f
  change N • Meter.coordinates (N * Frozen.measuredVar μ d t b,x) = _
  apply Prod.ext
  · rw [Meter.measured_clock hn,hg]
    change _ = Real.sqrt (Frozen.measuredMatrix μ d t b).det / (d₀ * Frozen.measuredVar μ d t b)
    rw [d₀,one_div,inv_mul_eq_div,div_div_eq_mul_div]
    ring
  change N • x = N • entries (Frozen.measuredMatrix μ d t b)
  rw [←hg,Trajectory.Body.entries_G]
  rfl

end Gauge
end Critical.Shield.Method.Vary

import PaperAlignment.FractionFull

/-! The tensor point estimate before changing the filtering reference.
The L² test and the damping are chosen after the velocity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionDampedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}



namespace Gauge.Board

theorem fraction_tensor_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J C E : ℝ)
    (hb : β ≤ 1/100000000) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
        s.FractionSafe w → w ∈ Plate β J A →
        let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
        ∀ v, Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1) T v → d.ScalarTests v E := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (transport W φ m B)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (Shot.detector_run W φ m B E hb)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (Shooting.final_margin C)
  filter_upwards [small_cutoff W φ m B,
    eventually_ge_atTop U,eventually_ge_atTop V,eventually_ge_atTop Y,
    eventually_ge_atTop (|Tangent.cost C| + 1),eventually_ge_atTop (184*(1+C)),
    eventually_ge_atTop (64:ℝ)] with N he h₀ h₁ h₂ h₃ h₄ h₅
  intro A θ M w s d hs hp T v hv
  have hl := d.fit.low
  obtain ⟨hg,hq⟩ := Plate.coupling hp (by linarith only [h₅]) hl
  have hg' : w.2.1.2.1 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left h₅ (sq_nonneg w.2.1.2.1)
    nlinarith only [hh,hq,sq_nonneg (w.2.1.2.1-1)]
  have hd := (leading_le hp.2.2 (by linarith only [d.small])
    (s.pos.trans_le (Plate.limits hp s.pos.le).1)).2
  have hb' := Shooting.detector_velocity d.fit hg hg' hC (h₃.trans hl) (h₄.trans hl) hd hv
  obtain ⟨U,D,ht,hh,hnonneg,hu⟩ :=
    d.detector_solution hg hg' hC (hY A (h₂.trans hl))
      (fun X hx hv => (hU A (h₀.trans hl) d (he d hp) X hx hv).2) hb' hv
  exact hV A (h₁.trans hl) (s.endShot d.fit d.small) d.room hg hb'
    (hs (by unfold Critical.Budget.a; linarith) (s.endShot d.fit d.small) d.room.self_of_nhds) ht hh hnonneg hu


def TensorPoint (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M E : ℝ) : Prop :=
  Nonempty (Gauge W φ m B N) ∧ ∀ (s : Gauge W φ m B N) (w : Input), w ∈ Plate β J N →
    Through (s.rolling (-w.1) w.2.1) P (-N/100) (2*R) →
    ∃ (d : Board s w N θ M) (v : State),
      Shooting.Decays N N θ C w.2.1.2.1 (leading w.2.1) d.physicalReadings v ∧
      d.ScalarTests v E

theorem FullFractions.damped (h : FullFractions W φ m B) (hb : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ E : ℝ, ∀ᶠ N in atTop, TensorPoint W φ m B J R N C θ M E := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with J hJ
  filter_upwards [hJ,eventually_ge_atTop (0:ℝ)] with C hC hc
  intro θ ht hu
  filter_upwards [hC θ ht hu] with M hM
  intro E
  filter_upwards [hM,fraction_tensor_tests (B:=B) W φ m J C E hb hc] with N hN htest
  refine ⟨hN.1,?_⟩
  intro s w hw hy
  obtain ⟨hs,d,hd⟩ := hN.2 s w hw hy
  obtain ⟨v,hv⟩ := hd.tensor
  exact ⟨d,v,hv,htest d hs hw v hv⟩

#print axioms FullFractions.damped
end Gauge.Board
end Critical.Shield.Method.Vary

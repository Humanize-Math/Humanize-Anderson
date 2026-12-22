import PaperAlignment.FractionSafe
import PaperAlignment.AmplitudePoint
import Critical.PivotRoom

/-! No continuation past the last fixed-fraction shot is needed for either
the open parameter domain or the damped test. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionRoomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



namespace NearSite
open private room_of_margin from Critical.PivotRoom

theorem plate_room (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J) :
    ∀ᶠ A in atTop, ∀ {w : Input}, w ∈ Gauge.Plate β J A →
      ∀ s : Gauge W φ m B A, ∀ᶠ u in 𝓝 w, s.Room u := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((Gauge.clock_bound W φ q m).and hg)
  have he : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨U,hu⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (show 0 < β/256 from div_pos q.beta (by norm_num))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (64*(2*J))] with N hT hU hN hJ
  intro w h s
  have hm := h.1
  obtain ⟨hclock,⟨v⟩⟩ := ht _ (hT.trans hm)
  have hs := h.2.2
  exact room_of_margin s (hN.trans_le hm) h.2.1 (v.strength_open hs (hclock v hs))
    (mass_open (by positivity) (hJ.trans_le hm) v.pos hs)
    (hs.small.trans_lt (hu _ (hU.trans hm)))

end NearSite
namespace Gauge.Board

theorem fraction_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J C E : ℝ)
    (hb : β ≤ 1/100000000) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
        s.FractionSafe w → w ∈ Plate β J A →
        let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
        ∀ v, Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1) (Shooting.axisRows T) v → d.ScalarTests v E := by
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
    d.axis_detector_solution hg hg' hC (hY A (h₂.trans hl))
      (fun X hx hv => (hU A (h₀.trans hl) d (he d hp) X hx hv).2) hb' hv
  exact hV A (h₁.trans hl) (s.endShot d.fit d.small) d.room hg hb'
    (hs (by unfold Critical.Budget.a; linarith) (s.endShot d.fit d.small) d.room.self_of_nhds) ht hh hnonneg hu

end Gauge.Board
end Critical.Shield.Method.Vary

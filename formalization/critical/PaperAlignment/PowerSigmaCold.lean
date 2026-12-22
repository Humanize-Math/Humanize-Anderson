import PaperAlignment.PowerSigmaAdvance
import Critical.SpatialRestartOrbitTerminalTail

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanColdInstRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option Elab.async false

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

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}


theorem peel_ratio (y : ℝ) :
    radiusTime (y-Real.log thermalSpan/2) = radiusTime y/thermalSpan := by
  unfold radiusTime
  have he : Real.exp (2*(y-Real.log thermalSpan/2)) = Real.exp (2*y)/thermalSpan := by
    rw [show 2*(y-Real.log thermalSpan/2) = 2*y-Real.log thermalSpan by ring,Real.exp_sub,
      Real.exp_log thermalSpan_pos]
  simpa only [two_mul,Real.exp_add,pow_two] using he

omit [HeatRatio] in
private theorem ratio_shift {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → Op} {p : ℕ} {σ σ' : ℝ} {hs : 0 < σ} {ht : 0 < σ'}
    {r E : ℝ} (he : σ = σ')
    (h : Arc.Entries μ p hs r V E) :
    Arc.Entries μ p ht r V E := by
  subst σ'
  exact h

private theorem ratio_entry {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → Op} {p : ℕ} {t M' : ℝ} (ht : PointCut.RatioSpan t y)
    (ht' : radiusTime t = radiusTime y/thermalSpan) (ha : M' = M)
    (hn : 1 ≤ M) (hC : 0 < C)
    (hread : Arc.Entries μ p (Force.peeling t) (Real.exp t) V (C*Arc.Scale.price M' p)) :
    Arc.Entries μ p (show 0 < radiusTime y*heatRatio by have := Alarm.Mass.pos y; have := heatRatio_pos; positivity)
      (Real.exp y) V (thermalSpan^6*C*Arc.Scale.price M p) := by
  subst M'
  have hn' := mul_nonneg hC.le (Arc.Scale.pos hn p).le
  have hz' : radiusTime t/16 = radiusTime y*heatRatio := by
    rw [ht']
    have hh := heatRatio_pos
    unfold thermalSpan
    field_simp
    ring
  obtain ⟨h₁,h₂⟩ := ht.pair
  refine ratio_shift hz' (hs:=Force.peeling t) ?_
  intro x z
  refine (hread x z).mono (mul_nonneg (Arc.weight_pos (Real.exp_pos _) x z).le (by positivity)) ?_
  refine mul_le_mul (Arc.weight_mono (Real.exp_pos _) h₁ x z) ?_ (by positivity)
    (Arc.weight_pos (Real.exp_pos _) x z).le
  exact (div_le_div_of_nonneg_left hn' (by have := thermalSpan_pos; positivity)
    (pow_le_pow_left₀ (by have := thermalSpan_pos; positivity) (show Real.exp y/thermalSpan ≤ Real.exp t by
      exact (div_le_iff₀' thermalSpan_pos).mpr h₂) 6)).trans_eq (by have := thermalSpan_pos; field_simp; ring)

theorem entries_ratio (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {a : Course (Space Ω) m}, a.i.length = M → ∀ {j : ℕ}, j < a.r.k →
      PointCut.BeforeRecord W φ m B J rates a j →
      ∀ {y : ℝ}, y ∈ a.r.arc j → a.r.logPoint 0 ≤ y-Real.log thermalSpan/2 →
      ∀ p : ℕ, 0 < p → Arc.Entries (supply P) p
        (show 0 < radiusTime y*heatRatio by have := Alarm.Mass.pos y; have := heatRatio_pos; positivity)
        (Real.exp y) (courseField a j y) (C*Arc.Scale.price M p) := by
  obtain ⟨C,hC,hh⟩ := PointCut.ratio_entries hc hz hmv hm
  refine ⟨thermalSpan^6*C,by have := thermalSpan_pos; positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with M hM hn
  intro a ha j hj ho y hy hstart p hp
  let t := y-Real.log thermalSpan/2
  have hs : radiusTime t = radiusTime y/thermalSpan := peel_ratio y
  have htime : radiusTime y = thermalSpan*radiusTime t := by rw [hs]; exact (mul_div_cancel₀ _ thermalSpan_pos.ne').symm
  have hv : PointCut.RatioSpan t y :=
    ⟨sub_le_self _ (half_pos (Real.log_pos ((by norm_num : (1:ℝ) < 2).trans_le thermalSpan_two))).le,htime.le⟩
  have ht' := hM (a:=a) ha hj ho hy hv hstart htime p hp
  exact ratio_entry hv hs ha hn hC ht'

theorem prefix_ratio (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (g : Gauge W φ m B (-w.1)), -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    ∀ {j : ℕ} (hj : j < s.grid.k), PointCut.BeforeRecord W φ m B J rates (g.sample w.2.1) j →
      ∀ {y : ℝ} (hy : y ∈ s.grid.arc j), y < -β*(-w.1) →
      (g.sample w.2.1).r.logPoint 0 ≤ y-Real.log thermalSpan/2 →
      ∀ p : ℕ, 0 < p → ∀ x z, Bound ν₀ p (fun u =>
        physicalHeatSmoothedKernel (show 0 < radiusTime y*heatRatio by have := Alarm.Mass.pos y; have := heatRatio_pos; positivity) ((h.contact hj.le hy).field u) (x,z))
        (Arc.weight (Real.exp y) x z*(C*Arc.Scale.price M p/(Real.exp y)^6)) := by
  obtain ⟨C,hC,hh⟩ := entries_ratio hc hz hmv hm
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with M hM hn
  intro A s w h g he hl hf j hj ho y hy ht hstart p hp x z
  obtain ⟨hk,hy',_⟩ := h.pulse_arc g hl hf hj hy ht
  have ht' := hM ((g.at_length w.2.1).trans he) hk ho hy' hstart p hp
  exact pulse_bound (h.pulse_entries g hl hf hj hy ht ht') hp (Real.exp_pos _)
    (mul_nonneg hC.le (Arc.Scale.pos hn p).le) (h.contact hj.le hy).field_meas x z


end Room
namespace Board.Green
def ratioCold {Y : Type} [MeasurableSpace Y] (b : Contact Y β) : 0 < b.S*heatRatio :=
  mul_pos b.positive heatRatio_pos
end Board.Green
end Gauge
end Critical.Shield.Method.Vary
end


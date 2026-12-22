import Critical.SpatialRestartSwitchApply
import Critical.SpatialRestartSwitchBands
import Critical.SpatialRestartSwitchSix
import Critical.SpatialRestartSwitchBill
import Critical.TransitArcDuoZones
import Critical.TransitArcDuoFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnRawArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000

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



variable {x : State}
open Scan


open LinearFlow.Meter
variable {ξ : ℝ}



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

open Cubic.Warm

theorem turn_lift {f d₀ : ℝ} (hf : 0 < f) (hβ : 8*f < 3*β/4)
    (hs : ∀ᶠ N in atTop, TwoSurfaces W φ m B J R f d₀ K N)
    (ha : ∀ᶠ A in atTop, AlignedTurns W φ m B f C A) :
    ∀ᶠ N in atTop, RawTurns W φ m B J R f d₀ C N := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp ha
  filter_upwards [hs,discount_turn hf K, eventually_ge_atTop A₀,eventually_ge_atTop (8/f),
    eventually_ge_atTop (1:ℝ)] with N hu hb hu' ht hn
  intro M θ g x u σ t y i p hi hx h X fr hy hy' hk hx' hσ hv hp α _ _ hl hr z z'
  have hg := coefficients_turn hn hσ
  have ht' : 8 ≤ f*M := by
    rw [mul_comm]
    exact (div_le_iff₀ hf).mp (ht.trans p.low)
  have he (j : ℕ) (hj : j ∈ Finset.Ico i (g.grid.firstFace y)) :
      let τ := g.grid.logPoint (j+1)
      Cubic.Ordered.tube (radiusTime τ) z z' *
        ‖Cubic.Ordered.basic ν₀ (h.records t X) z z' (j+1) τ -
        Cubic.Ordered.basic ν₀ (h.records t X) z z' j τ‖ ≤
        Cubic.Ordered.width (radiusTime τ) (Fintype.card α) * Real.exp (-f*N/64) ∧
      Cubic.Ordered.tube (radiusTime τ) z z' *
        ‖Cubic.Ordered.marked ν₀ (h.records t X) z z' (j+1) τ -
        Cubic.Ordered.marked ν₀ (h.records t X) z z' j τ‖ ≤
        Cubic.Ordered.width (radiusTime τ) (Fintype.card α) * (Real.exp (-f*N/64)*σ) := by
    intro τ
    have hj₀ := (Finset.mem_Ico.mp hj).2
    have hj₁ : j+1 < g.grid.k := (show j+1 ≤ g.grid.firstFace y from hj₀).trans_lt hk
    have hj₂ : j < g.grid.k := hj₁.le
    obtain ⟨hstart,ho,ho',hw⟩ := hp j hj hj₁
    have hτ : τ < -β*M :=
      (g.grid.logPoint_mono (show j+1 ≤ g.grid.firstFace y from hj₀)).trans_lt
        (hy.arc.1.trans_lt hy')
    have hs' : radiusTime τ ≤ Real.exp (-(f*M)) := by
      rw [radiusTime,← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hτ,mul_le_mul_of_nonneg_right hβ.le g.pos.le,mul_pos hf g.pos]
    obtain ⟨hc,ha⟩ := hu p hi hx h fr.around hσ t X hj₂ (g.grid.arc_right j) hstart hτ ho
    have ha' := (hu p hi hx h fr.around hσ t X hj₁ (g.grid.arc_left (j+1)) hstart hτ ho').2
    have hh := h₀ M (hu'.trans p.low) h hi hx fr hy hy'.le hx' hσ hv hj₀ hj₂ hw
      (fun a => (ha.plain a).upper.mono (div_le_div_of_nonneg_right hg.1
        (pow_nonneg hc.positive.le _)))
      (fun a => (ha'.plain a).upper.mono (div_le_div_of_nonneg_right hg.1
        (pow_nonneg hc.positive.le _)))
    exact hh.turn ha' ha hc ht' hs' hg.1 hn hσ hg.2
      (h.form_bands hj₂ (g.grid.arc_left (j+1)) t X)
      (h.form_bands hj₂.le (g.grid.arc_right j) t X)
      hl hr (hb (zero_le_one.trans hc.cost) p.low _ hr) z z'
  exact ⟨fun j hj => (he j hj).1,fun j hj => (he j hj).2⟩

theorem raw_turns
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) (hβ : β ≤ 1) {R : ℝ} :
    ∀ᶠ J in atTop, ∀ f > (0:ℝ), 8*f < 3*β/4 → ∀ d ≥ (0:ℝ), ∀ C : ℝ,
      ∀ᶠ N in atTop, RawTurns W φ m B J R f d C N := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 b.profiles b.moving hb
  filter_upwards [large_height φ (rateAt D) q.beta (5*R/4)] with J hJ
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt D)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e b.profiles b.moving
    (by norm_num) hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (MeanPath.first W φ m 2 J _ b.profiles b.moving hb hu)
    hp (h J _ e (le_max_right _ _) hu)
  obtain ⟨D',c',hD',hc',ho⟩ := duo_eighth ht hu b (R:=R) (by linarith only [hJ])
  intro f hf hf' d hd C
  obtain ⟨K,hK⟩ := supply_surfaces ho hD' hc' hf hd
  exact turn_lift hf hf' hK (aligned_turns W φ m B C hβ b.profiles hf hf')

end Room
end Gauge
end Critical.Shield.Method.Vary


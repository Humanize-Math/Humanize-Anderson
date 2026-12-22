import Critical.TangentDuoCrudeLimit
import Critical.TangentDuoSpinSheetCost
import Critical.AnnulusFreeTerminalClip
import Critical.TangentDuoSpinPaid
import Critical.AnnulusFreeRareExterior

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinFrameInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Shot.Thermal Room Even Board FreeSum
local notation "c₁" => 256*(1+|D₀|)
local notation "load₀" => b.terminalRows

structure SheetFrame (hi : i < endIndex) (X : Column) (g H : ℝ) : Prop where
  budget : SpinBudget (h:=h)
  shortage : Shortage A θ D₀
  tiny : θ ≤ 1/100000000
  large : 14688 ≤ A
  nonneg : 0 ≤ H
  reading : ∀ t, Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X t)
      (cellPrice A D₀ * (2*(load₀).D i X + Board.reserve A H))
  sharp : b.SpinSharp i X (Real.exp ((historyExponent m+52)*A)*H)
  excluded : (ν₀).real b.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A))
  report : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A
  cutoff : 1 ≤ D₀
  log : 400 ≤ Real.log A
  growth : 4*A^260 ≤ Real.exp A
  depth : (load₀).D i X ≤ H
  clipped : b.StrictClips X i
  price : FreeSum.Price A θ (c₁)
  supply : letI := b.turn_pos hi; ∀ t, b.SpinSupply hi X H t
  buffer : View.bufferConstant ≤ A
  size : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X)
    H (2*historyExponent m+60)
  coupling : 0 < g
  speed : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (7*A)*H
  normalized : forward (r₀) w.2.1.2.1 X ≠ 0 → |Shot.factor A (r₀) w.2.1.2.1 X| ≤ H
  rare : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A)
  account : s.Account (Real.exp (2*A))

end FlatBoard

open Alarm.OffBall Alarm.Selection Cubic.Warm Even
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
open TwoLoop.Return.Difference

theorem SensorSetup.spin_frames {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      p.MeasuredEnd → (-A,x,0) ∈ Plate β J A → 0<x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      (forward (Tangent.Radii.radius A A θ 0) x.2.1 X = 0 ∨
        σ ≤ readingLimit A * ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖) →
      ∀ i, ∀ hi : i < p.grid.part.count,
        p.terminalRows.D i X ≤ N^(1/50:ℝ)*σ →
        p.SheetFrame hi X x.2.1 (duoScale N σ) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [FlatBoard.measured_exclusion hcover hB family hT hh hδ hβ,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc)] with R hp hs
  filter_upwards [hp,ht.eventually hs,eventually_ge_atTop (0:ℝ)] with J hp hs hJ
  intro θ hθ hθ'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D₀ hD₀
  have hQ : ∀ᶠ A in atTop, FreeSum.normalPrice ≤ FreeSum.allowance A θ :=
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually (eventually_ge_atTop _)
  have he := FlatBoard.sheet_growth
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (hs.and (hp.and
    ((terminal_size W φ m B hnorm (by linarith only [hh])).and
       ((spin_high W φ m B hh).and ((Gauge.account W φ m B).and
       ((Room.coord_small (W:=W) (B:=B) φ m).and
       ((FreeSum.price hθ (show 0 ≤ 256*(1+|D₀|) by positivity)).and
       ((FreeSum.shortage D₀ hθ).and (hQ.and (he.and
       (Real.tendsto_exp_atTop.eventually
          (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2))))))))))))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (14688:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 400),
    eventually_ge_atTop FreeSum.View.bufferConstant,eventually_ge_atTop (4*φ.radius),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hn hN hlog hbuf hφ h₂
  intro A M σ x s d p hme hP hg hq hrun b r v L hσ hm hL hl e X hscaled i hi hD
  obtain ⟨hs,hp,hsize,hhigh,ha,hc,hw,hcash,hQ,he,hr⟩ := hT' A (hn.trans d.fit.low)
  have hw' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨ha',hv,_,hf⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw'
  have hH := hσ.le.trans ha'
  have h₁ : 64 ≤ A := (by linarith only [hN] : 64 ≤ N).trans d.fit.low
  have hθ₁ : θ ≤ 1/100000000 := by linarith only [hθ']
  have hv' := hv.trans (mul_le_mul_of_nonneg_left ha' (Real.exp_pos _).le)
  have hprice := hD.trans (turn_scale_price d.fit.positive.le hσ.le)
  let a := d.room.self_of_nhds
  have hss : (ν₀).real (a.safe (s.grid.firstFace (p.grid.atTime i)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A) := by
    refine hs a hs' hrun _ ?_
    have hb := p.terminal_levels hi.le
    change s.grid.firstFace (p.grid.atTime i) ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hb
    rwa [p.grid.last] at hb
  have hε : a.data.i.ε * φ.radius < 1 / 2 := by
    have hu : a.data.i.ε = Real.exp (-(-(-A))) := record_scale a.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ.trans d.fit.low,Real.add_one_le_exp A]
  have hforward : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  have hnrm : forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ duoScale N σ := by
    intro hne
    refine (hf ?_).trans ha'
    intro hz
    change e = 0 at hz
    exact hne (by rw [hforward,hz]; rfl)
  have hsize' : p.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
      (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X)
      (duoScale N σ) (2*historyExponent m+60) := by
    by_cases hz : e = 0
    · exact p.spin_quiet_size (by rw [hforward,hz]; rfl) hH i
    exact hsize p hH hs₀ hv' ((hf hz).trans ha') i
  have hbig : duoScale N σ ≤ A*σ := by
    unfold duoScale Tangent.Origin.root
    rw [←Real.rpow_mul_natCast (zero_le_one.trans d.fit.positive.le),show (1/100:ℝ)*(10:ℕ) = 1/10 by norm_num]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_self_of_one_le (by linarith only [hN] : 1 ≤ N) (by norm_num)).trans d.fit.low) hσ.le
  refine ⟨hc a hε _,hcash,hθ₁,hN.trans d.fit.low,hH,
    p.spin_reading i h₁ hsize' hH (ha s) hr hss,(hhigh p hH hs₀ hv' hnrm i),
    hp p hme hP hrun,hr,hD₀,hlog.trans (Real.log_le_log (zero_lt_one.trans d.fit.positive) d.fit.low),
    he,hprice,p.strict_clips i h₁ he hσ.le hbig (spin_small_cell hcash hθ₁)
      hsize' hH (ha s) hr hss hprice hscaled,hw,?_,hbuf.trans d.fit.low,
    hsize',hg,hv',hnrm,hss,ha s⟩
  letI := p.turn_pos hi
  exact p.spin_supply hi h₁ hsize' hH (ha s) hr hss hcash hQ

end Board
end Gauge
end Critical.Shield.Method.Vary

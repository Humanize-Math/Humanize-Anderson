import Critical.TangentDuoTurnField
import Critical.TangentDuoTurnSmall
import Critical.TangentFlowPulseSupply
import Critical.SpatialRestartOrbitTerminalLate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus

/-- The measured Green price, with the two rare-event bounds supplied
by the prefix and a single unconditional report bound. -/
theorem SensorSetup.suffix_turn {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hgrad : GradientPlates W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ N in atTop, ∀ {A M D₀ σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ i < p.grid.part.count,
        (∀ k ≤ i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        e ≠ 0 →
        (∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
          (s.grid.firstFace (p.grid.atTime (i+1))))) 128 (p.turnReport i X y) (A^(1/100:ℝ)*duoScale N σ)) →
        p.TurnPrices i X (duoScale N σ) (greenChoice q).κ := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hu : 0 ≤ u := by linarith only [g.large,historyExponent_nonneg m]
  have hsurvey := panel_survey W φ m hB family
    (add_nonneg (frozenExponent_nonneg m K) (by norm_num : (0:ℝ) ≤ 60)) hu
    g.turn_clipping g.restart hT hh hδ hβ hg
  have hfar := turn_far W φ m hB family (ζ₀:=plateDepth (frozenExponent q m.H K))
    g.spatial hT hh hδ hβ (greenChoice q)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    ht.eventually (terminal_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hcover.1 hcover.2),
    ht.eventually hgrad,hsurvey,ht.eventually hfar] with R hR hcal hs hrp he hsurvey hfar
  filter_upwards [hcal,ht.eventually hs,ht.eventually hrp,ht.eventually he,hsurvey,
    ht.eventually hfar,eventually_ge_atTop (0:ℝ),
    Room.supply_cold W φ m hB family hT hh (by linarith only [hδ,q.beta]) hβ hg hR]
    with J hcal hs hrp he hsurvey hfar hJ hcold
  obtain ⟨C,hC,hcold⟩ := hcold
  obtain ⟨n,hn,χ,hχ,hsurvey⟩ := hsurvey
  intro θ hθ hθ₂
  let o := 80+2+2*(4*turnSites n)+46
  obtain ⟨D,hchain⟩ := turn_chain g hd family hnorm hh hβ hθ hθ₂ hn (o:=o) le_rfl
  have hθ' : θ ≤ 1/50000 := by linarith only [hθ₂]
  have hsmall := turn_small (J:=J) (R:=R) W φ m hB g.localized (greenChoice q) hC.le (o+2) hθ hθ' hβ
  have hlog := (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop (1:ℝ))
  obtain ⟨T,hT₀⟩ := eventually_atTop.mp (hcal.and (hs.and (hrp.and
    (he.and ((hsurvey o).and (hchain.and ((hsurvey (o+2+2)).and
      (hsmall.and (hcold.and (hlog.and (hfar χ hχ D)))))))))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ), Tangent.Origin.grows.eventually
      (eventually_ge_atTop (64*(J+40)))] with N hT₁ hN h₂
  intro A M D₀ σ x s d p hD hsig hline hP hg hq hrun b r v L hσ hm hL hl e X i hi hD₁ hne hfirst
  obtain ⟨hc,hs,hrp,he,hsurvey,hchain,hsurvey',hsmall,hcold,hlog,hfar⟩ := hT₀ A (hT₁.trans d.fit.low)
  have hdc := SensorLine.common d hline hsig
  let H := N^(1/50:ℝ)*σ
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨hG,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH : σ ≤ H := le_mul_of_one_le_left hσ.le
    (Real.one_le_rpow (by linarith only [hN]) (by norm_num))
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hX := hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  have hn := d.fit.positive.le
  have hH₁ : H ≤ A * duoScale N σ :=
    (turn_scale_price hn hσ.le).trans (le_mul_of_one_le_left (hσ.le.trans hG) (hn.trans d.fit.low))
  have hden (k : ℕ) (hk : k ≤ i) : 1/(4*A) ≤ |(s.flat_shot p.grid k).denominator d.room.self_of_nhds| :=
    hc d.room.self_of_nhds p.room hP hq' hrun (s.flat_shot p.grid k) (p.terminal_before (hk.trans_lt hi))
  rcases le_total (Real.exp (p.grid.atTime i)^2) (A^(o+2)*s.startTime) with hlow|hhigh
  · have hfront : -A/100 < -β*A := by nlinarith only [hβ,s.pos]
    exact hsmall hcold p hP (Shot.terminal_through s hrun hfront) hD hdc.mask (hs _ hs' hrun)
      hs₀ (hsurvey' p hs' hrun hdc.mask) (X:=X) (hσ.le.trans hH) (hσ.le.trans hG) hH₁ hX
      (turn_opening_size d p hJ hN h₂ hg hσ hm hL hl) i hi hden hlow hfirst
  have hp := hsurvey p hs' hrun hdc.mask
  have hpoly (j : ℕ) (_hj : j ≤ p.grid.part.count) :=
    he d.room.self_of_nhds (s.flat_shot p.grid j).bound (s.flat_shot p.grid j).arc
      (p.grid.interval j).2 rfl hs' hrun
  obtain ⟨ρ,hρ,hpieces⟩ := hchain p hD hdc hs₀ (hs _ hs' hrun) (hrp _ hs' hrun)
    hp hpoly (X:=X) hX ((le_abs_self _).trans ((ha hne).trans hH))
    ((le_abs_self _).trans ((ha hne).trans hG)) hH₁ i hi hD₁ hden hhigh
  have hlast : s.grid.firstFace (-β*A) ≤ s.grid.k := by
    rw [←p.grid.last]
    exact (s.flat_shot p.grid _).bound
  have h₀ : A^28*s.startTime ≤ (Real.exp (p.grid.atTime i))^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hn.trans d.fit.low)
      (show 28 ≤ o+2 by unfold o; omega)) s.startTime_pos.le).trans hhigh
  exact hfar p hs' hrun hi hlog hθ' g.turn_margin.1 g.turn_margin.2
    (d.raw_from_frozen hsig hlast hp.cells) hρ h₀ (hσ.le.trans hG) hpieces hfirst

end Board
end Gauge
end Critical.Shield.Method.Vary

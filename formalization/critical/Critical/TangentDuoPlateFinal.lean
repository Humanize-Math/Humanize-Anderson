import Critical.TangentDuoPlateChain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem extensive_clip {u : ℝ} (g : SensorSetup W φ m B K u) :
    Clipping W φ (256*(((frozenExponent q m.H K+60)+1)+11)+10) B := by
  obtain ⟨T,ht⟩ := g.restart
  have he : 256*(((frozenExponent q m.H K+60)+1)+11)+10 ≤ 256*((u+1)+2) := by
    linarith only [g.large']
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add he (le_refl 1))) i.length_pos.le))⟩

/-- The measured large-slot estimate, derived from the observations that
precede the insertion. The comparison width is the original one. -/
theorem SensorSetup.suffix_entry {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ N in atTop, ∀ {A M C D₀ σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C A θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ i < p.grid.part.count,
        (∀ k ≤ i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        ∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
          (s.grid.firstFace (p.grid.atTime (i+1))))) 128 (p.insertionRow i X y) (A^(-1/5:ℝ)*duoScale N σ/2) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hu : 0 ≤ u := by linarith only [g.large,historyExponent_nonneg m]
  have hw : Gauge.sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have henergy := Room.terminal_energy W φ m hB family K g.spatial_plus hT hh hδ hβ hd hw g.localized
  have hsurvey := panel_survey W φ m hB family
    (add_nonneg (frozenExponent_nonneg m K) (by norm_num : (0:ℝ) ≤ 60)) hu
    (extensive_clip g) g.restart hT hh hδ hβ hg
  filter_upwards [g.suffix_slots hcover hsc hB family hnorm hT hh hδ hβ hg hd,
    terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    ht.eventually (terminal_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hcover.1 hcover.2),
    ht.eventually henergy,hsurvey] with R hR hcal hs hrp he hsurvey
  filter_upwards [hR,hcal,ht.eventually hs,ht.eventually hrp,ht.eventually he,hsurvey,
    eventually_ge_atTop (0:ℝ)] with J hJ' hcal hs hrp he hsurvey hJ
  obtain ⟨n,_,χ,hχ,hp⟩ := hJ'
  obtain ⟨n',hn,_,_,hsurvey⟩ := hsurvey
  intro θ hθ hθ₂
  let f := 80+2+2*(4*n')+46
  let o := f+2+2*(4*n)
  have ho : 80+2+2*(4*n')+46 ≤ o := by unfold o f; omega
  have hchain := plate_chain g hd family hnorm hh hβ hθ hθ₂ hχ hn ho
  obtain ⟨T,hT₀⟩ := eventually_atTop.mp (hcal.and (hs.and (hrp.and
    ((he (by norm_num : (0:ℝ)<1/2) (by norm_num)).and ((hsurvey o).and hchain)))))
  filter_upwards [hp θ hθ hθ₂ f (by unfold f; omega),eventually_ge_atTop T,
    eventually_ge_atTop (64:ℝ), Tangent.Origin.grows.eventually
      (eventually_ge_atTop (64*(J+40)))] with N hp hT₁ hN h₂
  intro A M C D₀ σ x s d p hD hsig hline hP hr hg hq hrun b r v L hσ hm hL hl e X i hi hD₁
  refine hp d p hD hsig hline hP hr hg hq hrun (L:=L) (v:=v) hσ hm hL hl i hi hD₁ ?_
  intro hne
  obtain ⟨hc,hs,hrp,he,hsurvey,hchain⟩ := hT₀ A (hT₁.trans d.fit.low)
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
  obtain ⟨_,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH : σ ≤ H := le_mul_of_one_le_left hσ.le
    (Real.one_le_rpow (by linarith only [hN]) (by norm_num))
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hX := hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  refine hchain p hD hdc hs₀ (hs _ hs' hrun) (hrp _ hs' hrun)
    (hsurvey p hs' hrun hdc.mask) ?_ hX ((le_abs_self _).trans ((ha hne).trans hH)) i hi hD₁ ?_
  · intro j hj
    exact he _ (s.flat_shot p.grid j).bound (s.flat_shot p.grid j).arc
      (p.terminal_before hj) hs' hrun
  intro k hk
  exact hc d.room.self_of_nhds p.room hP hq' hrun (s.flat_shot p.grid k)
    (p.terminal_before (hk.trans_lt hi))

end Board
end Gauge
end Critical.Shield.Method.Vary

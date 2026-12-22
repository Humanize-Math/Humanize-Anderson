import Critical.SpatialRestartOrbitTerminalRegistered
import Critical.SpatialRestartOrbitTerminalTransfer
import Critical.SpatialRestartMacroVelocity
import Critical.TangentDuoSize
import Critical.TangentDuoPanelIdle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance terminalClaimsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot TwoLoop.Return.Difference

theorem suffix_registered (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hnorm : Collar.normalized m) (hh : 103 < m.H)
    {J θ : ℝ} (hJ : 0 ≤ J) (hθ : 0 < θ) (hu : θ ≤ 1/5000000000) (D₀ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A M σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ i < p.grid.part.count,
        p.SpinChecks i X x.2.1 (duoScale N σ) (256*(1+|D₀|)) →
        (e ≠ 0 → p.TurnPrices i X (duoScale N σ) (greenChoice q).κ) →
        (∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace
          (p.grid.atTime (i+1))))) 128 (p.insertionRow i X y)
          (A^(-1/5:ℝ)*duoScale N σ/2)) →
        p.ReturnBounds i X x.2.1 (duoScale N σ) := by
  have hc : 0 < 256*(1+|D₀|) := by positivity
  have hu' : θ ≤ 1/50000 := hu.trans (by norm_num)
  have hc' : 0 ≤ 2*historyExponent m + 60 := by linarith only [historyExponent_nonneg m]
  obtain ⟨A₀,hS⟩ := eventually_atTop.mp
    ((FlatBoard.terminal_size W φ m B hnorm (by linarith only [hh])).and
      ((FlatBoard.terminal_transfer W φ m B (greenChoice q) hc').and
      ((FlatBoard.spin_registered W φ m B hθ hu' hc).and
      ((annular_powers hθ hc).and
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).eventually
        (eventually_ge_atTop 4))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N h₀ hN h₂
  intro A M σ x s d p hg hq b r v L hσ hm hL hl e X i hi hfree hgreen hjump
  obtain ⟨hsize,htrans,hf,hpow,hp⟩ := hS A (h₀.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  obtain ⟨hs,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH := hσ.le.trans hs
  have hD : 0 ≤ p.terminalRows.D i X := ENNReal.toReal_nonneg
  have hA : 1 ≤ A := (by linarith only [hN] : 1 ≤ N).trans d.fit.low
  have hA' := zero_lt_one.trans_le hA
  refine ⟨hf p hi hg hH hD hfree,?_,?_⟩
  · by_cases he : e ≠ 0
    · have hsize' := hsize p hH hs₀
        (hv.trans (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le))
        ((ha he).trans hs) (i+1)
      exact fun y => htrans p hi hpow.2.1 hu' hH hsize' (hgreen he) y (hjump y)
    have hzero : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = 0 := by
      have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
        Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
      rw [hfwd,not_not.mp he]
      rfl
    intro y
    refine Capped.mono ?_ (show 0 ≤ reserve A (duoScale N σ) by unfold reserve; positivity)
    refine ⟨_,Bound.zero (H:=ℝ),?_⟩
    apply ae_restrict_of_ae
    let r' := s.flat_shot p.grid i
    have hz' : forward (Tangent.Radii.radius A A θ 0) ((-A,x,0) : Input).2.1.2.1 X = 0 := hzero
    filter_upwards [p.quiet_response hz' (i+1) (s.grid.firstFace (p.grid.atTime i))] with z hz
    have hz₀ : Shot.insertion (d.room.self_of_nhds.contact r'.bound r'.arc) z 0 = 0 := by
      ext1 f
      change kineticJet (0:State) (Shot.lift (d.room.self_of_nhds.contact r'.bound r'.arc) z f) = 0
      have hh := kineticJet_bound (0:State) (Shot.lift (d.room.self_of_nhds.contact r'.bound r'.arc) z f)
      have hv₀ : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv₀,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    simp [transferRow,earlierMark,FlatBoard.earlierJet,Room.correctedJet,hzero,hz,Reading.drift,
      Shot.sandwich,show Shot.insertion (d.room.self_of_nhds.contact (s.flat_shot p.grid i).bound
        (s.flat_shot p.grid i).arc) z 0 = 0 from hz₀]
  · have hcost : 4*A^(-1/5:ℝ) ≤ A^(1/5000:ℝ)*A^(-1/8:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hp (Real.rpow_pos_of_pos hA' _).le).trans ?_
      rw [←Real.rpow_add hA',←Real.rpow_add hA']
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    intro y
    refine Capped.mono (hjump y) ?_
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right hcost hH]

end Board
end Gauge
end Critical.Shield.Method.Vary

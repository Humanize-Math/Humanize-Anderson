import Critical.AnnulusFreeTerminalDivide
import Critical.AnnulusFreeTerminalMiddle
import Critical.AnnulusFreeTerminalFar
import Critical.TangentDuoSpinActualLocal
import Critical.TangentDuoTurnField
import Critical.TangentDuoTurnSmall
import Critical.TangentFlowPulseSupply
import Critical.SpatialRestartOrbitTerminalLate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinActualAxisFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.spin_actual_axis {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hgrad : GradientPlates W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ (i : ℕ) (hi : i < p.grid.part.count),
        (∀ k < i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        e ≠ 0 →
        p.SpinAxis hi X (duoScale N σ) := by
  obtain ⟨a⟩ := Room.pulse_lens_charges q
  obtain ⟨e₀'⟩ := Room.pulse_initial_lenses q
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores (W:=W) (φ:=φ) family hh hB hδ hβ hT)
  filter_upwards [hh₀,g.spin_divide hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad,
    g.spin_actual_excursions hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad] with R hr hsplit hexc
  filter_upwards [hr,hsplit,hexc,eventually_ge_atTop (0:ℝ)] with J hj hsplit hexc hJ
  intro θ hθ hu
  obtain ⟨o,D,_ho,hsplit⟩ := hsplit θ hθ hu
  specialize hexc θ hθ hu
  let c := 2*historyExponent m+60
  have hc : 0 ≤ c := by unfold c; linarith only [historyExponent_nonneg m]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (12000*((D+171:ℕ):ℝ)/a.κ),
    eventually_ge_atTop (2*relayThreshold e₀'.γ (o+1))]
    with D₀ hM hw hthreshold
  have hmid := spin_middle W φ m B hd a e₀' c o D (zero_lt_one.trans_le hM) hw
    (by linarith only [hthreshold])
  have hlog := (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop (1:ℝ))
  obtain ⟨T,hT₀⟩ := eventually_atTop.mp (hj.and ((terminal_size W φ m B hnorm
    (by linarith only [hh])).and (hmid.and ((spin_far q Ω c hc).and
      ((Board.switch_ready W φ m B).and hlog)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ), Tangent.Origin.grows.eventually
      (eventually_ge_atTop (64*(J+40))),hsplit,hexc] with N hT₁ hN h₂ hsplit hexc
  intro A M σ x s d p hD hsig hline hP hg hq hrun b r v L hσ hm hL hl e X i hi hD₁ hne
  obtain ⟨hact,hsize,hmid,hfar,hready,hlog⟩ := hT₀ A (hT₁.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨hG,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hH := hσ.trans_le hG
  have hz := hsize p hH.le hs₀ (X:=X)
    (hv.trans (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le)) ((ha hne).trans hG) i
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have he₁ := s.grid.first_spec he₀ hstop.ge
  have r₁ : s.Shot (-β*A) := ⟨he₁.1,he₁.2⟩
  let h := d.room.self_of_nhds
  specialize hact s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at hact
  have h₀'' : h.Activation (s.grid.firstFace (-β*A)) (Real.exp (-β*A)) :=
    hact s le_rfl rfl hs' r₁ le_rfl hrun
  have h₀ : s.grid.firstFace (p.grid.atTime i) ≤ s.grid.firstFace (-β*A) := by
    rw [←p.grid.last]
    exact p.terminal_levels hi.le
  have hm' := hmid p hi hH hlog (SensorLine.common d hline hsig).mask
    (fun j hj => h₀'' j (hj.trans_le h₀)) hz
  have hu' : p.SpinMiddle hi X (duoScale N σ) := by
    apply hm'
    rcases hsplit d p hD hsig hline hP hg hq hrun hσ hm hL hl i hi hD₁ hne with hdawn|⟨j,hpast⟩
    · exact Or.inl hdawn.2
    refine Or.inr ⟨j,hpast,?_⟩
    cases i with
    | zero =>
      have hj₀ := Nat.eq_zero_of_le_zero hpast.1
      subst j
      have ha := d.fit.positive.le.trans d.fit.low
      have hlt : 1 < A^16 := one_lt_pow₀ (d.fit.positive.trans_le d.fit.low) (by decide)
      exact False.elim ((not_lt.mpr hpast.2.1)
        (lt_mul_of_one_lt_left (Real.exp_pos _) hlt))
    | succ i =>
      exact hexc d p hD hsig hline hP hg hq hrun hσ hm hL hl i hi
        (fun k hk => hD₁ k (Nat.lt_succ_of_le hk)) hne _ (p.spin_middle_clock hpast)
  intro pt hpt
  exact ⟨hu' pt hpt,hfar p (hready s) hlog hi hH hz pt⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

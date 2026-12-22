import Critical.TangentDuoRouteJump
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Cubic.Feed (duoScale)
open Tangent.Origin
variable {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem compensate_jump
    (hs : 0 < σ) (hm : cellMassSpeed A N J σ b r)
    (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*v| ≤ 800/Real.sqrt N)
    (hJ : 0 ≤ J) (h₀' : 64*(J+40) ≤ root N) :
    let e := arcDirection b r v (σ • L)
    let H := N^(1/50:ℝ)*σ
    σ ≤ H ∧ ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*A)*σ ∧
      Readings.size (x.2.1/(root N)^2) (compensation (r₀) e) ≤ H := by
  intro e H
  have hn := d.fit.positive.le
  have hr : root N ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/100:ℝ) ≤ 1)
  have hN : root N ≤ Real.exp A :=
    hr.trans (d.fit.low.trans (by linarith only [Real.add_one_le_exp A]))
  have hq : 1 ≤ root N := by linarith only [h₀',hJ]
  have hq' : root N ≤ N^(1/50:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h₁ : (J+1601)*σ ≤ H := by
    exact mul_le_mul_of_nonneg_right ((by linarith only [h₀',hJ] : J+1601 ≤ root N).trans
      hq') hs.le
  refine ⟨le_mul_of_one_le_left hs.le (hq.trans hq'),
    jet_speed d.fit hm hs hL hl (by linarith only [h₀',hJ,hN])
      (by linarith only [h₀',hJ,hN]),?_⟩
  have h₂ : |v| ≤ 800*σ := (origin_slope hl hs).trans
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr hn))
  have h₃ : ‖σ • L‖ ≤ σ := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hL
  have h₄ := origin_mass d.fit hm hs
  have h₅ : |2*v| ≤ 1600*σ := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₂]
  simp only [e,Readings.size,compensation,Tangent.expense,arcDirection,abs_zero,zero_mul,zero_add,
    abs_norm]
  exact ((add_le_add (add_le_add h₄ h₅) h₃).trans (by linarith only [h₁] : J*σ+1600*σ+σ ≤ H))


theorem jump_reserve {N σ : ℝ} (hn : 1 ≤ N) (hs : 0 ≤ σ) :
    reserve N (N^(1/50:ℝ)*σ) ≤ N^(-1/5:ℝ)*duoScale N σ/2 := by
  have hp := zero_lt_one.trans_le hn
  unfold reserve duoScale root
  rw [←mul_assoc _ (N^(1/50:ℝ)),←Real.rpow_add hp,←Real.rpow_add hp,
    ←Real.rpow_mul_natCast hp.le,←mul_assoc (N^(-1/5:ℝ)),←Real.rpow_add hp]
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn ?_) hs) (by norm_num) (by norm_num) (by positivity)
  norm_num

open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus
open Room
theorem SensorSetup.green_jump {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ →
    ∀ᶠ N in atTop, ∀ {A C σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, ∀ y : PT,
        eLpNorm (d.transferJump hi X y) 128 (d.pointLaw (i+1)) ≤
          ENNReal.ofReal (N^(-1/5:ℝ)*duoScale N σ/2) := by
  have hp := flat_transfer W φ q hB m.H zero_lt_one K (m:=m)
    rfl h.width h.localized family h.spatial hT hh hδ hβ hg
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  have hv := h.flat_views hcover hB family hnorm hT hh hδ hβ hg hd
  filter_upwards [hp,hs,hv] with R hp hs hv
  filter_upwards [hp,hs,hv,eventually_ge_atTop (0:ℝ)] with J hp hs hv hJ
  intro θ M hθ
  obtain ⟨χ,r,D,f,n,hχ,hf,hD,hr,hv⟩ := hv θ M hθ
  filter_upwards [hp hχ r D f n hf θ M hD hr, hs, hv, eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hp₀ hs hv hN h₂
  intro A C σ x s d hsig hline hP hr hg hq b t v L hσ hm hL hl e X H hD hS
  have hL₀ : -(-A,x,(0:State)).1 ≤ 2*A := by dsimp;linarith only [s.pos]
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  obtain ⟨hs,hc,_⟩ := hs d hP hL₀ hS' hq
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  obtain ⟨hH,hv',hx⟩ := d.compensate_jump hσ hm hL hl hJ h₂
  have hX : d.FlatScale X H := d.flat_velocity hg (hσ.le.trans hH) (hv'.trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH hσ.le
      (Real.exp_pos _).le)) hx hD
  have hrel := hv d hsig hline hs hc hP hS' hw hr hX
  intro i hi y
  obtain ⟨E,hrep,hy⟩ := hrel i hi
  rw [d.jump_to_frozen hd hsig hi hr]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (jump_reserve d.fit.positive.le hσ.le))
  exact hp₀ d hP hS' hs hc hw hr hX hi (by linarith only [h.large,historyExponent_nonneg m] :
    24 ≤ u) hrep (fun h => (hd h (s.scheduled d.fit d.small hi).bound).1) hy y

end Board
end Gauge
end Critical.Shield.Method.Vary

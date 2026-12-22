import Critical.TangentDuoMass
import Critical.SpatialRestartMacroVelocity
import Critical.TransitFlatEntry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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





open Trajectory (direction)

open Match Origin
local notation "StateColumn" => Match.Velocity MatrixData
variable {x : State} {u₀ σ : ℝ} {hb : β ≤ 1/100000000}

theorem first_estimate {f : StateColumn →ₗ[ℝ] ℝ} {G F : StateColumn → ℝ}
    {X : StateColumn} {g U S : ℝ} (p : Tangent.Budget) (hp : 1 ≤ p.C)
    (hK : 0 ≤ K) (hs : 0 ≤ σ) (hD : 2*K*U ≤ S) (hF : 100*p.C*U ≤ S)
    (h : StationaryStart f G F g K) (hX : X.1 = 0)
    (hE : Tangent.expense X.2.1 (X.2.2.1/g) ‖X.2.2.2‖ ≤ U*σ) (hU : 0 ≤ U) :
    G X ≤ S*σ/2 ∧ F X ≤ 2*p.slack (S*σ) := by
  obtain ⟨hd,_,hf⟩ := h X hX
  refine ⟨hd.trans ?_,hf.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hE hK,mul_le_mul_of_nonneg_right hD hs]
  have hc : 0 < 100*p.C := by linarith only [hp]
  refine (div_le_div_of_nonneg_right hE (by norm_num : (0:ℝ) ≤ 20)).trans ?_
  rw [Budget.slack,← mul_div_assoc,le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_right hF hs,mul_nonneg hc.le (mul_nonneg hU hs)]

variable {b : ℝ → State} {r l : ℝ} {L₀ : Coordinates.Kinetic}

theorem first_expense {t g : ℝ}
    (hN : 1 ≤ N) (hs : 0 < σ) (hL : ‖L₀‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hg : 0 < g) (ht : |t^2*deriv (fun u => (b u).1) r| ≤ 2*J*σ) :
    let X := readingVelocity t g (arcDirection b r l (σ • L₀))
    Tangent.expense X.2.1 (X.2.2.1/g) ‖X.2.2.2‖ ≤ (2*J+1601)*σ := by
  intro X
  have ha : |l| ≤ 800*σ := (origin_slope hl hs).trans
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr hN))
  have hk : ‖σ • L₀‖ ≤ σ := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hL
  have he : |2*g*l/g| ≤ 1600*σ := by
    rw [show 2*g*l/g = 2*l from by field_simp; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ha]
  simp only [X,Tangent.expense,readingVelocity,arcDirection,abs_norm]
  linarith only [ht,he,hk]

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Board.start_stationary (d : Board s (-A,x,0) N θ M)
    (hf : FirstStationary W φ m B (J/2) N K hb)
    (hi : MeanPath.Interior (s.sample x) P R u₀)
    (hx : Trajectory.Body.Safe β J A x) (fr : s.FreeLevel x)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20) :
    StationaryStart (d.physicalReadings.m 0) (d.physicalReadings.D 0)
      (d.physicalReadings.F 0) x.2.1 K := by
  let e := d.price d.cumulant d.fourth
  have he := hf.on_level hi hx fr ht d.fit e
  have hd : d.physicalReadings.D 0 =
      (s.scheduled d.fit hb (Nat.zero_le _)).firstNorm d.room.self_of_nhds
        (Tangent.Radii.radius N A θ 0) := by
    funext X
    rw [d.reading_charge _ (Nat.zero_le _),d.charge_first]
  rw [hd]
  exact he

theorem FlatBoard.start_stationary {h : s.Room (-A,x,0)} (p : FlatBoard h θ D₀)
    (hf : FirstStationary W φ m B (J/2) A K hb)
    (hi : MeanPath.Interior (s.sample x) P R u₀)
    (hx : Trajectory.Body.Safe β J A x) (fr : s.FreeLevel x)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20) :
    StationaryStart (p.terminalRows.m 0) (p.terminalRows.D 0) (p.terminalRows.F 0) x.2.1 K := by
  let e : Bounds := ⟨p.terminalRows.D,p.terminalRows.U,p.terminalRows.F⟩
  let t := Tangent.Radii.radius A A θ 0
  let r := s.scheduled p.grid.fit hb (Nat.zero_le _)
  have he := hf.on_level hi hx fr ht p.grid.fit e
  have heq {y : ℝ} (a : s.Shot y) (hy : y = Real.log t) :
      a.massRow h p.room t = r.massRow h p.room t ∧
      a.firstNorm h t = r.firstNorm h t ∧
      Shot.firstFourth (a.pairedSymbol h p.room t) (Real.exp y) =
        Shot.firstFourth (r.pairedSymbol h p.room t) t := by
    subst y
    rw [Real.exp_log (p.grid.fit.pos (Nat.zero_le _))]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hm,hD,hF⟩ := heq (s.flat_shot p.grid 0) p.grid.first
  have hd : p.terminalRows.D 0 = r.firstNorm h t := by
    rw [← hD]
    funext X
    apply (s.flat_shot p.grid 0).first_of_null h t X
      (v:=p.terminalValue 0 X (p.terminalWalk X 0) (s.grid.firstFace (p.grid.atTime 0)))
    refine Filter.Eventually.of_forall fun z => ?_
    change Shot.factor A t x.2.1 X •
      (p.terminalMotion 0 X).response (s.grid.firstFace (p.grid.atTime 0)) z = 0
    rw [p.terminalMotion_zero]
    exact smul_zero _
  rw [hd]
  change StationaryStart ((s.flat_shot p.grid 0).massRow h p.room t) _
    (Shot.firstFourth ((s.flat_shot p.grid 0).pairedSymbol h p.room t)
      (Real.exp (p.grid.atTime 0))) _ _
  rw [hm,hF]
  simp only [measurements,min_eq_left (Nat.zero_le _)] at he
  exact he

/-- At fixed cutoff both initial tests use the same physical increment.
The two meshes have different initial radii and the second one uses its
own time normalisation. -/
theorem Board.both_starts
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hb : β ≤ 1/100000000) (hJ : 0 ≤ J) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {x : State}
      (d : Board s (-A,x,0) N θ M) {D₀ : ℝ} (q₀ : FlatBoard d.room.self_of_nhds θ D₀)
      {R u₀ : ℝ}, MeanPath.Interior (s.sample x) P R u₀ → Trajectory.Body.Safe β J A x →
      s.FreeLevel x → ∀ {σ l r : ℝ} {L : Coordinates.Kinetic} {b : ℝ → State},
      0 < σ → cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*l| ≤ 800/Real.sqrt N →
      let e := arcDirection b r l (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ p : Tangent.Budget, 1 ≤ p.C → p.C ≤ C →
      d.physicalReadings.D 0 X ≤ N^(1/50:ℝ)*σ/2 ∧
      d.physicalReadings.F 0 X ≤ 2*p.slack (N^(1/50:ℝ)*σ) ∧
      q₀.terminalRows.D 0 Y ≤ N^(1/50:ℝ)*σ/2 ∧
      q₀.terminalRows.F 0 Y ≤ 2*p.slack (N^(1/50:ℝ)*σ) := by
  obtain ⟨K,hK,hs₀⟩ := first_stationary W φ m B (J/2) hb
  obtain ⟨T,hT⟩ := eventually_atTop.1 hs₀
  let U := 2*J+1601
  have hU : 0 ≤ U := by unfold U; positivity
  have hN := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)
  filter_upwards [eventually_ge_atTop T,hN.eventually (eventually_ge_atTop (2*K*U)),
    hN.eventually (eventually_ge_atTop (100*C*U)),
    ((tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).const_mul_atTop q.beta).eventually
      (eventually_ge_atTop (20*(1+Real.log (8*(2+1+B+1))/2)))] with N h₁ h₂ h₃ h₄
  intro A θ M s x d D₀ q₀ R u₀ hi hx fr σ l r L b hs hm hL hl e X Y p hp hc
  have ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20 := by
    change 20*(1+Real.log (8*(2+1+B+1))/2) ≤ β*N at h₄
    linarith only [h₄,mul_le_mul_of_nonneg_left d.fit.low q.beta.le]
  have hF := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 100)) hU).trans h₃
  have hg : 0 < x.2.1 := d.room.self_of_nhds.data.g_positive.trans_eq
    (values d.room.self_of_nhds.pos x d.room.self_of_nhds.inside).2.1
  have h₅ := first_estimate p hp (zero_le_one.trans hK) hs.le h₂ hF
    (d.start_stationary (hT N h₁) hi hx fr ht) (X:=X) rfl
    (first_expense d.fit.positive.le hs hL hl hg
      ((origin_mass d.fit hm hs).trans (mul_le_mul_of_nonneg_right
        (by linarith only [hJ] : J ≤ 2*J) hs.le))) hU
  have h₆ := first_estimate p hp (zero_le_one.trans hK) hs.le h₂ hF
    (q₀.start_stationary (hT A (h₁.trans d.fit.low)) hi hx fr ht) (X:=Y) rfl
    (first_expense d.fit.positive.le hs hL hl hg
      (origin_mass q₀.grid.fit (macro_mass d.fit hm hJ) hs)) hU
  exact ⟨h₅.1,h₅.2,h₆⟩

end Gauge
end Critical.Shield.Method.Vary

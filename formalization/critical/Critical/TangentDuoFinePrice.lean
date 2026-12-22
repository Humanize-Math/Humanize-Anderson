import Critical.TangentDuoRouteResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoFineStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem Board.fine_seeds
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hb : β ≤ 1/100000000) (hJ : 0 ≤ J) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {x : State}
      (d : Board s (-A,x,0) N θ M) {D₀ : ℝ} (q₀ : FlatBoard d.room.self_of_nhds θ D₀)
      {R u₀ : ℝ}, MeanPath.Interior (s.sample x) P R u₀ → Trajectory.Body.Safe β J A x →
      s.FreeLevel x → ∀ {σ l r : ℝ} {L : Coordinates.Kinetic} {b : ℝ → State},
      0 < σ → cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*l| ≤ 800/Real.sqrt N →
      let e := arcDirection b r l (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ p : Tangent.Budget, 1 ≤ p.C → p.C ≤ C →
      d.physicalReadings.D 0 X ≤ N^ε*σ/2 ∧
      d.physicalReadings.F 0 X ≤ 2*p.slack (N^ε*σ) ∧
      q₀.terminalRows.D 0 Y ≤ N^ε*σ/2 ∧
      q₀.terminalRows.F 0 Y ≤ 2*p.slack (N^ε*σ) := by
  obtain ⟨K,hK,hs₀⟩ := first_stationary W φ m B (J/2) hb
  obtain ⟨T,hT⟩ := eventually_atTop.1 hs₀
  let U := 2*J+1601
  have hU : 0 ≤ U := by unfold U; positivity
  have hN := tendsto_rpow_atTop hε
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
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoFineScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal


open Cubic.Feed (duoScale)

theorem RouteBalance.fine_price {ε : ℝ} {U W D G : ℝ} (h : RouteBalance N θ U)
    (ht : 0 ≤ θ) (hu : 16*θ ≤ ε) (hε : 8 ≤ N^ε) (hm : N ≤ M) (hm' : M ≤ 2*N)
    (hg : 0 < G) (hg' : 2 ≤ N*G^2) (hs : 0 < σ)
    (hd : D ≤ N^ε*σ) (hw : |W/σ| ≤ U/N) :
    flatPropagation M θ G D W + 3*reserve M (duoScale N σ) ≤ N^ε*σ/8 := by
  have hn : 1 ≤ N := by linarith only [h.positive]
  have hn' := zero_lt_one.trans_le hn
  have hm₁ := hn.trans hm
  have hm₀ := hn'.trans_le hm
  have hv : 1024 ≤ M^θ := h.factor.trans (Real.rpow_le_rpow hn'.le hm ht)
  let b := M^θ
  let Q := N^ε
  have hb : 1024 ≤ b := hv
  have hb₀ : 0 < b := by linarith only [hb]
  have hQ : 8 ≤ Q := hε
  have hQ₀ : 0 < Q := by linarith only [hQ]
  have hp : b^(1/8:ℝ) ≤ b/32 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hb] : 1 ≤ b)
      (by norm_num : (1:ℝ)/8 ≤ 1/2)).trans ?_
    rw [←Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right hb hb₀.le]⟩
  have hQb : b^(1/8:ℝ) ≤ Q := by
    have hm₂ : M ≤ N^2 := by nlinarith only [mul_le_mul_of_nonneg_right h.positive hn'.le,hm']
    unfold b Q
    rw [←Real.rpow_mul hm₀.le]
    refine (Real.rpow_le_rpow hm₀.le hm₂ (by positivity : 0 ≤ θ*(1/8))).trans ?_
    rw [←Real.rpow_natCast_mul hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast;linarith only [hu,ht])
  have h₁ : b^(1/8:ℝ)*(b⁻¹*D) ≤ Q*σ/32 := by
    calc
      _ ≤ b^(1/8:ℝ)*(b⁻¹*(Q*σ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
      _ ≤ b/32*(b⁻¹*(Q*σ)) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by field_simp; ring
  have hgn : 1 ≤ Real.sqrt N * G := by
    have h₁ : (Real.sqrt N * G)^2 = N*G^2 := by rw [mul_pow,Real.sq_sqrt hn'.le]
    nlinarith only [h₁,hg',show 0 ≤ Real.sqrt N * G by positivity]
  have h₂ : b^(1/8:ℝ)*(|W|/G) ≤ Q*σ/32 := by
    have hb' : |W|/G ≤ σ/32 := by
      rw [abs_div,abs_of_pos hs,div_le_div_iff₀ hs hn'] at hw
      have hgi : Real.sqrt N ≤ N*G := by
        simpa only [← mul_assoc,Real.mul_self_sqrt hn'.le,mul_one] using
          mul_le_mul_of_nonneg_left hgn (Real.sqrt_nonneg N)
      rw [div_le_iff₀ hg]
      apply le_of_mul_le_mul_right _ hn'
      linarith only [hw,mul_le_mul_of_nonneg_right (h.variance.trans hgi) hs.le]
    exact (mul_le_mul hQb hb' (by positivity) hQ₀.le).trans_eq (by ring)
  have h₃ : reserve M (duoScale N σ) ≤ Q*σ/64 := by
    have hu' : M^(1/5000:ℝ)*M^(-1/8:ℝ)*Tangent.Origin.root N^10 ≤ 1 := by
      unfold Tangent.Origin.root
      rw [←Real.rpow_mul_natCast hn'.le,← Real.rpow_add hm₀]
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn'.le hm (by norm_num : 0 ≤ (1/100:ℝ)*↑(10:ℕ)))
        (by positivity)).trans ?_
      rw [←Real.rpow_add hm₀]
      exact Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num)
    unfold reserve duoScale
    linarith only [mul_le_mul_of_nonneg_right hu' hs.le,mul_le_mul_of_nonneg_right hQ hs.le]
  change b^(1/8:ℝ)*(b⁻¹*D+|W|/G) + 3*reserve M (duoScale N σ) ≤ Q*σ/8
  rw [mul_add]
  linarith only [h₁,h₂,h₃,mul_nonneg hQ₀.le hs.le]

theorem grid_enlargement {ε X Y : ℝ} (hn : 2 ≤ N) (hm : N ≤ M) (hm' : M ≤ 2*N)
    (ht : 0 ≤ θ) (hu : 16*θ ≤ ε) (hx : 0 < X) (hy : 0 < Y)
    (hxy : X/Y ≤ (M^θ)^2) :
    X^2 ≤ N^(ε/2)*Y^2 := by
  have hn' : 1 ≤ N := by linarith
  have hN := zero_lt_one.trans_le hn'
  have hM := hN.trans_le hm
  have he : M ≤ N^2 := by nlinarith only [mul_le_mul_of_nonneg_right hn hN.le,hm']
  rw [←div_le_iff₀ (sq_pos_of_pos hy),←div_pow]
  refine (pow_le_pow_left₀ (div_pos hx hy).le hxy 2).trans ?_
  rw [←Real.rpow_mul_natCast hM.le,←Real.rpow_mul_natCast hM.le]
  refine (Real.rpow_le_rpow hM.le he (by positivity : 0 ≤ θ*↑(2:ℕ)*↑(2:ℕ))).trans ?_
  rw [←Real.rpow_natCast_mul hN.le]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by push_cast; linarith only [hu])

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoFineTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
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
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

theorem fine_posted {ε : ℝ} {U σ g : ℝ} (hN : Board.RouteBalance N θ U)
    (ht : 0 ≤ θ) (hu : 16*θ ≤ ε) (hε : 8 ≤ N^ε) (hm : N ≤ A) (hm' : A ≤ 2*N)
    (hg : 0 < g) (hg' : 2 ≤ N*g^2) (hs : 0 < σ)
    (hd : b.terminalRows.D i X ≤ N^ε*σ) (hw : |b.terminalRows.b i X/σ| ≤ U/N)
    (hr : b.ReturnBounds i X g (duoScale N σ)) (z : Atom) :
    eLpNorm (b.terminalPosted i X z) 128 ((ν₀).restrict (h.safe ((level) (i+1)))) ≤
      ENNReal.ofReal (N^ε*σ/8) := by
  have hp := ((hr.free z).add (hr.green z) (by decide)).sub (hr.jump z) (by decide)
  have he : b.terminalPosted i X z = fun y =>
      b.returnedRow i X z y + b.transferRow i X z y - b.insertionRow i X z y :=
    funext (b.terminal_posted_eq i X z)
  rw [← he] at hp
  have hb := hp.mono (show _ ≤ N^ε*σ/8 by
    linarith only [hN.fine_price ht hu hε hm hm' hg hg' hs hd hw])
  have hv := (hb.bound (b.terminal_posted_meas i X z)).upper
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hv
  exact hv

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end


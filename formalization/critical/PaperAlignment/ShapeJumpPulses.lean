import PaperAlignment.ShapeJumpTwins
import PaperAlignment.ShapeSolveCharge
import PaperAlignment.ShapeSolveAccount
import PaperAlignment.ShapeJumpPast
import Critical.TangentSlotMeasured

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpPulsesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpPulsesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpPulsesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}
def shapePulseRead (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k) (x : PT) (z : ℕ → Ω) :=
  let a := (h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
  Reading.report a.positive (Shot.sandwich a z (forward (r₀) w.2.1.2.1 X).2.1
    (totalMotion d hk X i z)) x

theorem shapePulsePrice (hd : DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2) m B)
    (hk : k ≤ endIndex) (hi : i < (F₀.pinned rₛ).grid.k) (x : PT) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe i),
      (σ₀)*frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x z =
      ‖d.shapePulseRead ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X hi x z‖ := by
  have hc : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : (-(σ₀)) • (v₀) = forward (r₀) w.2.1.2.1 X := by
    unfold passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
  let a := (h₀).frozenFace hi
  have he (z : ℕ → Ω) (T : Op) :
      ‖Reading.report a.positive (Shot.sandwich a z (v₀).2.1 T) x‖ =
      slotKernel a z (v₀).2.1 T x.1 x.2 := by
    rw [Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (pow_nonneg a.positive.le 3)]
    rfl
  have hp := (pause_le (F₀.pinned rₛ) N θ k i).trans hk
  filter_upwards with z
  have hz : totalMotion d hp X i z = -(σ₀) • d.driftState hp X z i := by
    rw [driftState,smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
  rw [d.shapeInertEvaluation]
  simp only [shapePulseRead,←d.frozen_to_face hd hi,hz,←hv]
  change _ = ‖Reading.report a.positive (Shot.sandwich a z (-(σ₀) • (v₀).2.1)
    (-(σ₀) • d.driftState hp X z i)) (x.1,x.2)‖
  rw [report_scale a z (-(σ₀)) (v₀).2.1 (d.driftState hp X z i) x.1 x.2,
    norm_mul,Complex.norm_real,norm_neg,Real.norm_of_nonneg hc.le,he]

open ShapeGauges.Move

def shapePulseMark (board : Board (F₀.pinned rₛ) w N θ M) (hi : i ≤ endIndex) (X : TangentV) (a : Contact (ℕ → Ω) β)
    (p : PT) :=
  Move.traceEntry board hi hi X
    (fun z => Shot.returned a (board.site hi) z (Shot.normalPulse a p.1))
    (fun z => Shot.returned a (board.site hi) z (Shot.normalPulse a p.2))

theorem shapePulseEarlier (q : Plan β) :
    ∃ B₀ D γ : ℝ, 0 ≤ B₀ ∧ 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ ψ : UnitTorusMollifier} {m : Method q.setup}
      {N τ M A B : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {rₛ₀ : Set.Icc (0:ℝ) 1} (board : Board (F.pinned rₛ₀) w N τ M)
      {i l : ℕ} (hi : i ≤ Tangent.Radii.count N A τ) (X : TangentV)
      {c H : ℝ}, Move.Full board X 128 H c → ReadySwitch (F.pinned rₛ₀) → 1/β ≤ Real.exp A →
      2 ≤ A → level (F.pinned rₛ₀) N τ i ≤ l → ∀ (hl : l ≤ (F.pinned rₛ₀).grid.k) {t : ℝ} (ht : t ∈ (F.pinned rₛ₀).grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 → 4*(board.site hi).S ≤ radiusTime t →
      ∀ p : PT, ∀ {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (Seed.product P : Measure (ℕ → Ω)).restrict (board.room.self_of_nhds.safe (level (F.pinned rₛ₀) N τ i)) →
      (∀ᵐ z ∂μ, board.absent hi l t p z) →
        let a := board.room.self_of_nhds.contact hl ht
        Capped μ 128 (shapePulseMark board hi X a p)
          (B₀*A^10*(radiusTime t/(board.site hi).S)^5*ShapeGauges.rowPrice board hi X/radiusTime t^3 +
            crossFee A c D γ (board.site hi).S*H) := by
  obtain ⟨D,κ,γ,hD,hκ,hγ,h⟩ := Room.pulse_legs q
  refine ⟨D^2*radialCost hκ,D,γ,mul_nonneg (sq_nonneg _) (radialCost_nn hκ),hD,hγ,?_⟩
  intro Ω _ _ _ P W φ ψ m N τ M A B w F rₛ₀ board i l hi X c H hc hr hβ ha hil hl t ht hs hR hb
    p μ _ hμ hv a
  have hh : radiusTime t = a.S := by
    change radiusTime t = RealAxis.HeatSymbol.time (-t)
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hf := h board.room.self_of_nhds hil hl ((F.pinned rₛ₀).scheduled board.fit board.small hi).arc ht
    ha hs hR (hb.trans_eq hh)
  exact hc.transported hi hr hβ hD hκ hγ hμ hR
    (hv.mono fun z hz => hf z p.1 (hz p.1 (.inl rfl)))
    (hv.mono fun z hz => hf z p.2 (hz p.2 (.inr rfl)))

theorem shapePulseRestart (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k)
    (hj : j ≤ endIndex) (p : PT) (z : ℕ → Ω) :
    let a := (h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
    d.shapePulseRead hk X hi p z =
      ((a.S^3:ℝ):ℂ)*(shapePulseMark d hj X a p z -
        pulseChange a (Move.force d hj hj X) (totalMotion d hk X i) p z) := by
  intro a
  let b := d.site hj
  let v := forward (r₀) w.2.1.2.1 X
  let D := Move.force d hj hj X
  let E := totalMotion d hk X i
  simp only [shapePulseRead,report_normal]
  rw [Shot.restart a b z (a.principal.trans b.principal.symm) v.2.1 _ (D z)]
  unfold shapePulseMark Move.traceEntry pulseChange
  rw [Move.current_eq]
  <;> rfl

theorem shapePulseOrigin (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k)
    (p : PT) (z : ℕ → Ω) :
    let a := (h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
    d.shapePulseRead hk X hi p z =
      ((a.S^3:ℝ):ℂ)*(seedWarm N A θ w X a p z -
        pulseChange a 0 (totalMotion d hk X i) p z) := by
  intro a
  let v := forward (r₀) w.2.1.2.1 X
  let D := totalMotion d hk X i
  simp only [shapePulseRead,report_normal,seedWarm,pulseChange,Pi.zero_apply]
  rw [Shot.entry,Shot.entry,ContinuousLinearMap.zero_apply,add_zero,sub_zero,inner_add_right]
  ring

def shapeStopCharges (c : ℝ) (r : ℕ) : Prop :=
  ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
    ∀ x X : TangentV, ∀ {j : ℕ} (hj : j < endIndex),
    let z := h.geometry d.fit hg hq
    let P₀ := z.budget h.ready
    let H := d.shapeRequest P₀ z.size x X j
    Move.Full d X 128 H c → ∀ {i} (hi : i < (F₀.pinned rₛ).grid.k), i < level (F₀.pinned rₛ) N θ (j+1) →
      ∀ {l : ℕ} (hl : l ≤ j), StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j r i l →
      ∀ (p : PT) {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (ν₀).restrict ((h₀).safe i) →
      let hℓ : l ≤ endIndex := hl.trans hj.le
      (∀ᵐ z ∂μ, d.absent hℓ i ((F₀.pinned rₛ).grid.logPoint (i+1)) p z) →
      Capped μ 128 (shapePulseMark d hℓ X ((h₀).contact hi.le ((F₀.pinned rₛ).grid.arc_right i)) p)
        (A^(oldPower r)*H/((F₀.pinned rₛ).grid.t (i+1))^3)

theorem shapeStopping (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F₀.pinned rₛ) w N θ M) (r : ℕ), d.shapeStopCharges (C:=C) c r := by
  obtain ⟨B₀,D,γ,_,_,hγ,h⟩ := shapePulseEarlier q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((shape_switch_ready W φ ψ m B).and ((cross_small hγ c D).and (thin_large.and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),eventually_ge_atTop B₀]
    with N hn hn' hn''
  intro A θ M C F₀ rₛ w d r hr hg hq x X j hj z p H hs i hi hi' l hl hv u μ _ hμ hℓ hy
  obtain ⟨h₂,h₃,h₄,hβ⟩ := h₀' A (hn.trans d.fit.low)
  let t := (F₀.pinned rₛ).grid.logPoint (i+1)
  have he : t ≤ Real.log (Tangent.Radii.radius N A θ (j+1)) :=
    ((F₀.pinned rₛ).grid.logPoint_mono hi').trans ((F₀.pinned rₛ).scheduled d.fit d.small hj).arc.1
  have hh : t ≤ -A/100 := he.trans (d.radius_upper hj)
  have ha : 2 ≤ A := by linarith only [hn'.trans d.fit.low]
  have hw : radiusTime t = (F₀.pinned rₛ).grid.t (i+1) := gate_time hi
  have hD := current_lag d hr hg hq x X hj.le (r:=r+1) hl (Nat.le_succ_of_le hv.2.1)
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((rowPrice_nonnegative d hℓ X).trans hD)
    (pow_pos (F₀.pinned rₛ).pos (r+1))
  have hx := (F₀.pinned rₛ).scheduled d.fit d.small hℓ
  have ht' : (d.site hℓ).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(Real.log (radius N A θ l))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ((h₂ F₀ rₛ).2.2 d.room.self_of_nhds hx.bound hx.arc).start
  have hs₁ : 4*(d.site hℓ).S ≤ radiusTime t := by rw [hw,d.site_time]; exact hv.2.2.2.1
  have hs₂ : radiusTime t ≤ A^(4*(r+2))*(d.site hℓ).S := by
    rw [hw,d.site_time]; exact hv.2.2.2.2
  have he' := h d hℓ X hs (h₂ F₀ rₛ) hβ ha hv.2.2.1 hi.le ((F₀.pinned rₛ).grid.arc_right i)
    (d.narrow hn' hj he) (h₄ hh) hs₁ u
    (hμ.trans (Measure.restrict_mono (Shot.later_safe d.room.self_of_nhds hv.2.2.1) le_rfl)) hy
  rw [←hw]
  exact he'.mono (reduced_price (hn''.trans d.fit.low) ha (d.site hℓ).positive
    (Alarm.Mass.pos t) (hw.trans_le ((F₀.pinned rₛ).grid.unit _ hi)) hH
    (rowPrice_nonnegative d hℓ X) hD (h₃ (d.site hℓ).positive ht') hs₂)


end Board
end Gauge
end Critical.Shield.Method.Vary
end

import PaperAlignment.ShapeJumpStopped
import PaperAlignment.ShapeJumpUniform
import PaperAlignment.ShapeJumpRetained
import PaperAlignment.ShapeSolveAccount
import Critical.SpatialWindowReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpSettleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpSettleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpSettleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

local notation "load₀" => Tangent.Match.ShapeSolve.Sensor.rows (shapeSensor d.room d.fit d.small (upperValue d))

theorem shapeFullScaled (X : TangentV) (hp : historyExponent m+52 ≤ c)
    (hh : ∀ {X : TangentV} {H : ℝ},
      ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      Move.Full d X 128 H (historyExponent m+52) ∧ Move.Full d X 256 H (historyExponent m+52)) :
    Move.Full d X 256 (scaling w A (r₀) X) c := by
  let σ := scaling w A (r₀) X
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hx : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (8*A)*σ := by
    unfold σ scaling Shot.factor
    split
    · rename_i h; rw [h,norm_zero];positivity
    rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _
  have hv := (hh (X:=X) (H:=σ) (hx.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [F₀.pos])) hσ.le))).2
  have ht := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hp F₀.pos.le)) hσ.le
  exact ⟨hv.1.trans ht,fun l hl => (hv.2.1 l hl).mono ht,
    fun hk l hl => (hv.2.2 hk l hl).mono ht⟩

theorem shapeSettle (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B K θ : ℝ) (hh : 103 < m.H)
    (r D f n : ℕ) (hf : 60 ≤ f) (hD : f+2+2*(4*n)+3 ≤ D)
    (hr : pdepth θ (f+2+2*(4*n)) ≤ r) {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ A in atTop, ∀ {M C J L : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A}
      {rₛ : Set.Icc (0:ℝ) 1} (d : Board (F.pinned rₛ) w A θ M)
      {E E' : Set (ℕ → Ω)} {j l : ℕ} (hj : j < Tangent.Radii.count A A θ)
      {X : TangentV} {H : ℝ},
      w ∈ Plate β J A → w.2.1.2.1 ≤ 1 → d.SafeCost → d.Certified → |M| ≤ A →
      Regime C A θ → l ∈ between (F.pinned rₛ) A θ j →
      0 ≤ H → ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X ≠ 0 →
      (∀ i, j-r ≤ i → i ≤ j → (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^r * H) →
      frozenExponent q m.H K+220 ≤ L → MeasurableSet E → MeasurableSet E' → E ⊆ E' →
      (ν₀).real ((d.room.self_of_nhds.safe (level (F.pinned rₛ) A θ (j+1))) \ E)ᶜ ≤
        Real.exp (-256*(4*(frozenExponent q m.H K+64)*A)) →
      ∀ hp : RateProbes (F.pinned rₛ) K, d.UniformGradient (j+1) hp χ E' →
      let a₁ := A^(r+13)*H/scaling w A (Tangent.Radii.radius A A θ 0) X
      d.shapeStoppedMoment hj X l f n (strip χ A*a₁) E →
      d.shapeRestarts j l (j-r) D 15 a₁ (Real.exp (L*A)) X →
      d.shapeFrozenRows hj X l f n (overhead θ D + (r+13) + offsetDegree χ A) (L+14) H E' := by
  obtain ⟨γ,hγ,hy⟩ := Room.frozen_slot q Ω
  have hc := slot_exponent m K
  let v := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
  filter_upwards [hy,Shot.slot_charge hc hγ,shape_switch_ready W φ ψ m B,
    Move.full_moments W φ ψ m B hh, count_length θ,
    eventually_ge_atTop (32770:ℝ),eventually_ge_atTop (Real.exp 2*(8*(2+1+B+1))),
    eventually_ge_atTop (2*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,shapeRetention W φ ψ m B hh,wide_margin θ D v]
    with A hg hp₀ hsw hfull hlen hA hB hφ hm hdep hret hwide M C J L w F rₛ d E E' j l hj X H
      hw hw' hs hcert hM g hl hH hv hx hnear hL he he' hsub hbad hp hgradient a₁ hstop hrest
  have hl' : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [F.pos]).trans hw.1
  have hw'' : d.room.self_of_nhds.data.g ≤ 1 := by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]; exact hw'
  have hn : ((j+1:ℕ):ℝ) ≤ A :=
    (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count A A θ from hj)).trans (hlen d.fit)
  let σ := scaling w A (Tangent.Radii.radius A A θ 0) X
  have hσ : 0 < σ := Shot.factor_pos A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
  have hf₀ : σ ≤ Real.exp (13*A)*H := (balancing_norm F.pos.le hx).trans hv
  have hreg := d.shapeRetainedRegister (hret d hl' hw'') hs hj hl hw hn
    (fun i _ hi => hcert i hi) hM (show 10 ≤ L by linarith only [hc,hL]) hH hv hf₀ hwide.1 hnear
  have one : 1 ≤ strip χ A := Real.one_le_exp_iff.mpr
    (mul_nonneg (half_pos (offset_pos hχ)).le F.pos.le)
  have hs₀ : σ * strip χ A ≤ Real.exp ((27/2)*A)*H := by
    refine (mul_le_mul_of_nonneg_right hf₀ (strip_nn χ A)).trans ?_
    rw [mul_right_comm,strip,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right (offset_le χ) F.pos.le,F.pos])) hH
  have hpos := F.pos
  have ha : (σ * strip χ A)*a₁ ≤ A^(r+13+offsetDegree χ A)*H := by
    rw [pow_add A (r+13)]
    refine le_trans (b:=A^(r+13)*Real.exp (offsetGain χ*A)*H) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (degree_range hχ (by linarith only [hA] : 1 < A)).1 (by positivity)) hH)
    refine le_trans (b:=A^(r+13)*strip χ A*H) ?_ ?_
    · change σ * strip χ A * (A^(r+13)*H/σ) ≤ _
      exact le_of_eq (by field_simp; ring)
    · gcongr
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (half_le_self (offset_pos hχ).le) hpos.le)
  rw [Nat.add_assoc (overhead θ D) (r+13)]
  have hℓ := (Finset.mem_Ico.mp hl).2
  refine d.shapeWideRows hreg hrest hwide.2 hH (mul_nonneg hσ.le (strip_nn χ A))
    hs₀ ha he' hℓ hp ?_
  have hd : DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2) m B :=
    sensor_jets W _ m B
  have hscaled := d.shapeFullScaled X (show historyExponent m+52 ≤ frozenExponent q m.H K
    by linarith only [frozenExponent_history m K]) (hfull d hl' hw'')
  refine d.shapeStoppedRows hj hℓ hw hn (hB.trans (by nlinarith only [hA] : A ≤ A^2))
    hφ hm hdep hf hA (fun hi => hg d.room.self_of_nhds hi hd (hsw F rₛ))
    (by linarith only [hc] : 0 ≤ frozenExponent q m.H K) hscaled hp₀ he hbad
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL hpos.le)) hp hreg.one one hsub
    hgradient hstop ?_
  intro i hi ht ht'
  have hj' := d.between_lt hj hl
  exact ⟨d.after_pause hj g hl (hi.trans hj') ht' hr,
    d.radii hj g hw hn hj' (hi.trans hj') hφ hm hdep hD ht'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

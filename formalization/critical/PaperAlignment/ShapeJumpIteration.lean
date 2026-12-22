import PaperAlignment.ShapeJumpBeyond

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpIterationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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

local instance shapeJumpIterationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpIterationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

open Cubic.Warm Critical.Shape.Sweep Tangent.Match.ShapeSolve
theorem shapeIteration (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (broad : Broad W φ ψ m B K) (J : ℝ) :
    ∀ᶠ R in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ o₀ : ℕ, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned rₛ) (-A,x,0) A θ M) {C : ℝ},
      (-A,x,0) ∈ Plate β J A → Through ((F.pinned rₛ).rolling A x) P (-A/100) (2*R) →
      d.SafeCost → d.Certified → d.Pulses → x.2.1 ≤ 1 →
      ∀ (g : Regime C A θ) (hg : 0 < x.2.1) (hq : x.2.1^2*A ≤ 64)
        {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A → ∀ v : TangentV,
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      let X := Tangent.Match.ShapeSolve.test p a b Y v
      X ≠ 0 → (∀ j, ∀ hj : j < Tangent.Radii.count A A θ,
        LocalBill d hj X (A^(-1/10:ℝ)*d.shapeRequest p z.size v X j)) ∧
        d.shapeActiveViews p z.size v X o₀ := by
  let L := frozenExponent q m.H K+400
  let u := 256*(L+16)+1
  let c := 4*(frozenExponent q m.H K+64)
  have he := slot_exponent m K
  have hu₀ : 0 ≤ u := by unfold u L; linarith only [he]
  have hc : 0 ≤ c := by unfold c; linarith only [he]
  have hc' : 256*(c+11)+10 ≤ 256*((u+1)+2) := by
    unfold c u L;linarith only [he]
  filter_upwards [shapeBeyond W φ ψ m hb family hT hh hδ hu broad J,
    shapeReceiver W φ ψ m hb family hT hh hδ hu broad,
    shape_frozen_survey W φ ψ m hb family broad.survey hu₀ hc le_rfl hc' hT hh hδ hu]
    with R hB hR hs θ hθ ht
  obtain ⟨χ,hχ,n,_,hv⟩ := hs J
  let b₀ := ⌈2/θ⌉₊
  let f := slotOfferWidth θ n b₀ + slotDepth θ n b₀ + historyWidth (2*n*b₀) + 60
  let width := f+2+2*(4*n)
  let r := restartPower θ n b₀ width + 1 + pdepth θ width
  let o := r+2*n*b₀+2
  let δ := min (offsetGain χ/8) (1/32000)
  have hd : 0 < δ := lt_min (div_pos (offset_pos hχ) (by norm_num)) (by norm_num)
  have hb' : 2 ≤ θ*b₀ := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  filter_upwards [hB hθ ht] with M hB o₀
  filter_upwards [hB hχ f n b₀ r (by unfold f; omega) hb'
    (by unfold f;omega) (by unfold f;omega) (by unfold f;omega)
    (by unfold r width;omega) (by unfold r width;omega),hR J θ M hd (max o o₀),hv f]
    with A hB hR hf F rₛ x d C hw hy hsc hcal hpu hw' g hg hq a b Y ha hb' hY v z p X hX
  have hne : forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 := by
    have hσ := d.fit.pos (Nat.zero_le _)
    have hρ : ∀ X : TangentV, forward (Tangent.Radii.radius A A θ 0) x.2.1 X = 0 ↔ X = 0 := by
      rintro ⟨a,b,t,U⟩
      simp [forward,div_eq_zero_iff,hσ.ne',hg.ne',Prod.ext_iff]
    exact mt (hρ _).mp hX
  let T (j : ℕ) := ∀ hj : j < Tangent.Radii.count A A θ,
    let H := d.shapeRequest p z.size v X j
    LocalBill d hj X (A^(-1/10:ℝ)*H) ∧
      ∀ l ∈ between (F.pinned rₛ) A θ j, ∀ i, ∀ hi : i ≤ j+1, j ≤ i+o₀ →
        Guard (d.pointLaw (j+1)) (d.room.self_of_nhds.touch l)
          (d.shapePastSlope (hi.trans hj) X l) (Real.exp (A/32000)*H)
  suffices hh : ∀ j, j < Tangent.Radii.count A A θ → T j from
    ⟨fun j hj => (hh j hj hj).1,fun j hj => (hh j hj hj).2⟩
  apply And.left (b:=∀ i, d.shapeEarlierGuards p z.size v X i o χ)
  apply d.shapeGuardInduction
  intro j hj hguard
  let H := d.shapeRequest p z.size v X j
  have hvel : ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (13*A)*H := by
    have hu : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
    exact shape_request d g hg hq (ha.trans hu) (hb'.trans hu) (hY.trans hu)
      (shapeSensor d.room d.fit d.small (upperValue d)) v hj.le
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hvel) (Real.exp_pos _)
  have hbills := hB d hw hy hsc hcal hpu hw' g hg hq ha hb' hY v hX hj
    (hf d hw hy hj) hguard
  obtain ⟨hpay,hview⟩ := hR d hw hy hsc hcal hw' g hg hq v X hj hne hvel hbills
  constructor
  · intro hj'
    refine ⟨hpay,?_⟩
    intro l hl i hi hgap
    refine (hview l hl i hi (hgap.trans (Nat.add_le_add le_rfl (le_max_right _ _)))).mono
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hH)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) F.pos.le).trans_eq (by ring)
  · intro l hl i hi hgap
    exact (hview l hl i hi (hgap.trans (Nat.add_le_add le_rfl (le_max_left _ _)))).mono
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) F.pos.le)) hH)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

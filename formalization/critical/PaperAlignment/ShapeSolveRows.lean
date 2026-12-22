import PaperAlignment.ShapeSolveSolo
import Critical.MeterSensorShared

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveRowsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {board} {l : ℕ} {D γ : ℝ}

variable (board)

def SlotProof (hj : j < endIndex) (X : Bloc) (g H c M' : ℝ) : Prop :=
  ∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) → ∀ hl : l ≤ F.grid.k,
      ∀ p : Ends, Capped ν₀ 8 (kept board (Board.lagged hj) X hl hx p)
          (Cubic.Warm.reach N*H/(radiusTime b)^3/4) ∧
        JointWindow W ((stageRoom).safe l) (shapeSlot board (Board.lagged hj) X hl hx p)
          p N τ c M' (radiusTime b) (insertionRate N*g^2*H/(radiusTime b)^3/4)

variable {board}
theorem SlotProof.restore {hj : j < endIndex}
    (h : SlotProof board hj X w.2.1.2.1 H c M')
    (hs : board.SafeCost) (hp : w ∈ Plate β J A) (hr : ReadySwitch (stage))
    (hw : ∀ {l : ℕ}, ∀ (hl : l ≤ F.grid.k) {y : ℝ} (hy : y ∈ F.grid.arc l),
      ∃ b : Shot.MotionData (stage) ((shapeMotion board (Board.lagged hj) X).response l),
        b.Transports ((stageRoom).contact hl hy).G ∧ b.Transports ((stageRoom).contact hl hy).fixedG)
    (hsc : ShapeScalable board X H (historyExponent m+52))
    (hβ : 1/β ≤ Real.exp A)
    (hf : ∀ {l} (hl : l ≤ F.grid.k) {t : ℝ} (ht : t ∈ F.grid.arc l), t ≤ -A/100 →
      (stageRoom).Port hl ht γ)
    (hH : 0 ≤ H) : Kept board hj X w.2.1.2.1 H c M' := by
  intro l hl t hx h₂ h₁ p
  have he : (ν₀).real ((stageRoom).safe l)ᶜ ≤ Real.exp (-(32*(historyExponent m+512))*A) := by
    refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr
      (Shot.later_safe (stageRoom) hl.2))) ?_
    exact (hs _ hj).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (by linarith only [crudePrice_history m])) F.pos.le))
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hp (board.fit.positive.le.trans board.fit.low)
  have hu : radiusTime t ≤ 1 := by
    have hu := (stageRoom).observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  have hb : t ≤ -A/100 := le_trans h₂.2 (by linarith only [board.radius_upper hj])
  obtain ⟨b,hb',_⟩ := hw h₁ hx
  have hm := kept_measurable (Board.lagged hj) X h₁ hx p hb'
  have hv := hsc.slot_upper (Board.lagged hj) h₁ hx hr hβ (hf h₁ hx hb) p
  have hv' := hv.mono (show 24*Real.exp A^28*(3*Real.exp ((historyExponent m+52)*A)*H) ≤
      24*Real.exp A^28*(3*Real.exp ((2*historyExponent m+60)*A)*H) from
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith only [historyExponent_nonneg m]) F.pos.le)) (by norm_num)) hH) (by positivity))
  obtain ⟨h₃,h₄⟩ := h l hl t hx h₂ h₁ p
  refine ⟨h₃,?_⟩
  rw [kept_eq] at hm hv' ⊢
  exact h₄.localize ((stageRoom).safe_meas h₁) hm hv' he
    (historyExponent_nonneg m) board.fit.positive.le board.fit.low hg (Alarm.Mass.pos t) hu hH

theorem marked_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M C J : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      board.SafeCost → board.Pulses → w ∈ Plate β J A → Regime C N τ → w.2.1.2.1 ≤ 1 →
      ∀ {X : Bloc} {H c M' : ℝ} {j : ℕ} (hj : j < Tangent.Radii.count N A τ),
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      SlotProof board hj X w.2.1.2.1 H c M' →
      Target board .rows hj X w.2.1.2.1 H c M' := by
  obtain ⟨γ,hγ,hy⟩ := shape_marked_schedule W φ ψ m B (historyExponent m+52)
  obtain ⟨u,_,hu⟩ := Room.open_port q
  filter_upwards [hy,hu,shape_travel_all W φ ψ m B,shape_scalable W φ ψ m B,
    eventually_ge_atTop (200*Real.pi),Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (128*64*exists_physicalHeatVector_norm_le_inverse.choose/β))]
    with A hs hport hw hsc hπ hb F r₀ N τ M C J w board hL hsafe hp hplate hr hg X H c M' j hj hv ht
  have hd : board.room.self_of_nhds.data.g ≤ 1 :=
    (Trajectory.Body.values board.room.self_of_nhds.pos w.2.1 board.room.self_of_nhds.inside).2.1.trans_le hg
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have h₀ := hsc board hL hd hv
  have h₁ := hs F r₀ board.fit
  have h₂ {l : ℕ} (hl : l ≤ F.grid.k) {y : ℝ} (hy : y ∈ F.grid.arc l) :=
    hw (r₀:=r₀) (s:=F.pinned r₀) board.room.self_of_nhds hL
      (shapeMotion board (Board.lagged hj) X) hl hy
  have hx := ht.restore (γ:=u) hsafe hplate h₁.ready h₂ h₀ h₁.small (by
    intro l hl t hx hu'
    apply hport board.room.self_of_nhds hl hx h₁.ready
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [F.pos,hu']),?_⟩
    rw [← le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [Real.add_one_le_exp (-t),hu',hπ]) hh
  exact (hx.solo hsafe hplate h₁.ready h₂ h₀ hb hh).direction hsafe hplate hp h₁ h₀ hr hg hh

#print axioms marked_rows
end ShapeGauges
end Critical.Shield.Method.Vary
end

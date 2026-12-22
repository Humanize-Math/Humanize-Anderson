import PaperAlignment.ShapeSolveSpatial
import Critical.MeterSensorRadial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveTwinsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveTwinsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveTwinsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem totalMotion_twin (h : Regime C N τ)
    (hτ : 0 < τ) (hk : k ≤ endIndex) (X : Bloc) (hw : w ∈ Plate β J A)
    (hi : i < F.grid.k) {S F' : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : F.grid.t i ≤ S)
    (hF : nearThreshold m (blend) M ≤ F') (hr : Cubic.Warm.zone N F' τ S ≤ R)
    (hL : (20*m.dependency)*A*Real.sqrt S ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → (stage).potentialAt i w z.1 u = (stage).potentialAt i w z.2 u) ∧
      (z.1 ∈ (stageRoom).safe i → z.2 ∈ (stageRoom).safe i →
        ∀ u : H₀, Inside u x (R/5) → totalMotion board hk X i z.1 u = totalMotion board hk X i z.2 u) := by
  obtain ⟨_,hr',hp⟩ := board.near_base hw hτ hi
    ((board.fit.site_le h (Nat.zero_le k) hk).trans ht) hs hF hr
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [(stage).large] : 1 ≤ A)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (F.grid.pos (a+1))))
  have hb : (cost₀) ≤ m.dependency*A*Real.sqrt S := by
    have := m.dependency_pos
    have := F.pos
    cases i with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ i =>
      refine (m.cost_bound (stage).grid (zero_lt_one.trans_le hn) i (Nat.lt_of_succ_lt hi)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le F.pos.le) m.dependency_pos.le)
        (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (mul_pos m.dependency_pos F.pos).le
  have hR : 0 < R/5 + (cost₀) := by positivity
  have hP : 2*(R/5 + (cost₀))+2*m.padding (blend) (stageRoom).data.i (stage).grid i ≤ R := by
    linarith only [hp i le_rfl,hb,hL]
  have hpad : 0 ≤ m.padding (blend) (stageRoom).data.i (stage).grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg (stageRoom).data.i.positive.le (blend).radius_nonneg) (le_max_left _ _)
  have he := (stageRoom).twin_match hi x hR (show _ ≤ R by linarith only [hP,hpad])
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [he,inputJet_twin (stageRoom) board.room hi (rad 0) X x hR hP,
    (stageRoom).match_rate (π₀) hi.le (testing R x),
    board.pack_near_zone h hτ hk (motionRows board X k) hi hw ht hF hr x,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae ((stageRoom).frozen_zero_on (π₀) hi.le hn)]
    with z hz hj hv hm' hs
  refine ⟨fun u h => (stageRoom).match_potential hz h,?_⟩
  intro h₃ h₄ u hf
  let V := (shapeMotion board hk X).perturb
  obtain ⟨_,hsafe,hn'⟩ := Board.sensor_jets W (blend) m B (stageRoom) hi.le
  have hgood := (stageRoom).frozenSafe_good (show z.1 ∈ (stageRoom).frozenSafe i by rw [hsafe];exact h₃)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x (R/5)
    (fun b hb y hy => hm' b hb y (hy.trans (by linarith only [hP,hpad]))) u hf
  rw [hn',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  have hu : (shapeMotion board hk X).response i z.1 u = (shapeMotion board hk X).response i z.2 u :=
    he'.trans (hv hz _ u hf)
  change (inputJet (stageRoom) (rad 0) X i z.1 + scanScale X • (shapeMotion board hk X).response i z.1) u =
    (inputJet (stageRoom) (rad 0) X i z.2 + scanScale X • (shapeMotion board hk X).response i z.2) u
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,hj h₃ h₄ _ hf,hu]

variable {board}

theorem ShapeScalable.total_price (h : ShapeScalable board X H c)
    (hk : k ≤ endIndex) (hi : i < F.grid.k) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 4 Y (3*Real.exp (c*A)*H) ∧ ∀ᵐ z ∂ν₀, z ∈ (stageRoom).safe i →
      ‖kinetic (v₀ X).2.1‖ + ‖totalMotion board hk X i z‖ ≤ Y z := by
  let L := Real.exp (c*A)*H
  let v := (forward (rad 0) w.2.1.2.1 X)
  have hv : ‖kinetic (v₀ X).2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp := (norm_nonneg _).trans hv
  obtain ⟨Y,hY,hy⟩ := h.charge hk hi.le
  have hc : Bound ν₀ 4 (fun z => L+Y z) (3*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add hY
      (by decide)).mono (by unfold L;linarith)
  refine ⟨_,hc,?_⟩
  filter_upwards [hy] with z hz hs
  exact add_le_add hv (hz hs)

end ShapeGauges
end Critical.Shield.Method.Vary
end

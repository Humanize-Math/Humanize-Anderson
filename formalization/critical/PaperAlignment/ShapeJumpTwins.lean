import PaperAlignment.ShapeJumpTape
import PaperAlignment.ShapeJumpTickets
import PaperAlignment.ShapeDriftParallel
import Critical.TangentSlotPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpTwinsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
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

local instance shapeJumpTwinsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpTwinsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}


local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "τ₀" => Real.sqrt (F₀.grid.t (i+1))
local notation "window₀" => A^4*(τ₀)
local notation "size₀" => A^3*(τ₀)
open Shot.Thermal
open Alarm.OffBall.Collar

theorem shapePausedPair
    (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1)) (x : UnitTorus) :
    let T (z : ℕ → Ω) := d.driftState ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X z i
    ∀ᵐ z ∂twins W (testing (sensorRadius (F₀.pinned rₛ) l) x),
      (∀ v : H₀, Inside v x (5*(window₀)) →
        (F₀.pinned rₛ).potentialAt i w z.1 v = (F₀.pinned rₛ).potentialAt i w z.2 v) ∧
      (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
        ∀ a : UnitTorus, ∀ u v : Dᵣ, Screen.Supported u (testing (window₀) a) →
          Screen.Supported v (testing (window₀) x) →
          ⟪(u:H₀),T z.1 (v:H₀)⟫_ℂ = ⟪(u:H₀),T z.2 (v:H₀)⟫_ℂ) := by
  intro T
  have hh := (pause_le (F₀.pinned rₛ) N θ k i).trans hk
  let V := (shapeMotion d hh X).perturb
  obtain ⟨hr,hp,hu⟩ := d.slot_interior hw hi hB hφ hm ha hf ht
  have he := (h₀).twin_match hi x hr (show _ ≤ sensorRadius (F₀.pinned rₛ) l by linarith only [hu,hp])
  filter_upwards [he,inputJet_twin (h₀) d.room hi (r₀) X x (r:=5*(window₀)) hr hu,
    (h₀).match_rate (π₀) hi.le (testing (sensorRadius (F₀.pinned rₛ) l) x),
    d.shapePausedSilent hk X hi hw nh hφ hm ha hf ht x] with z hz hj hv ht'
  refine ⟨fun v hv => (h₀).match_potential hz hv,?_⟩
  intro h₁ h₂ a u v h₃ h₄
  have h₅ : Inside (v:H₀) x (5*(window₀)) :=
    (show Inside (v:H₀) x (window₀) from h₄).mono
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hg : (h₀).frozenGood i z.1 := (h₀).frozenSafe_good (by rw [(h₀).frozenSafe_eq hi.le]; exact h₁)
  have heq := ht' hg a u v h₃ h₄
  rw [(h₀).frozenNoise_eq (π₀) i z.1,map_sub,ContinuousLinearMap.sub_apply,inner_sub_right] at heq
  let c := scaling w A (r₀) X
  have hT (y : ℕ → Ω) : T y = -c⁻¹ • (inputJet (h₀) (r₀) X i y +
      normalization A (r₀) w.2.1.2.1 X • (h₀).jointRate (π₀) i y (V.average volume y)) := rfl
  rw [hT,hT,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hj h₁ h₂ _ h₅]
  simp only [← Complex.coe_smul,inner_smul_right,inner_add_right]
  rw [sub_eq_zero.mp heq,hv hz _ _ h₅]

open Shot
def shapeInert (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k) (z : ℕ → Ω) :=
  sandwich ((h₀).frozenFace hi) z (passing w A (r₀) X).2.1
    (d.driftState ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X z i)

theorem shapeInertEvaluation (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k)
    (x : UnitTorus × UnitTorus) (z : ℕ → Ω) :
    frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x z =
    slotKernel ((h₀).frozenFace hi) z (passing w A (r₀) X).2.1
      (d.driftState ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X z i) x.1 x.2 := by
  unfold frozenEntry slotKernel
  have hh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a = b) (T : Op) :
      a^3 * ‖physicalHeatSmoothedKernel (warm_pos ha) T x‖ =
      b^3 * ‖physicalHeatSmoothedKernel (warm_pos hb) T x‖ := by subst b; rfl
  rw [one_mul]
  exact hh ((F₀.pinned rₛ).grid.pos _) ((h₀).frozenFace hi).positive ((h₀).frozen_time hi).symm _

theorem shapePausedEntry
    (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1))
    (hA : 32770 ≤ A) {E L : ℝ} (hh : SlotSize ((h₀).frozenFace hi) (size₀) L E)
    (x : UnitTorus × UnitTorus) :
    let T (z : ℕ → Ω) := d.driftState ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X z i
    let Y := frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x
    ∀ᵐ z ∂twins W (testing (sensorRadius (F₀.pinned rₛ) l) x.2),
      z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
      ‖Y z.1 - Y z.2‖ ≤ 4096*L^11*Real.sqrt E *
        ((1+‖kinetic (passing w A (r₀) X).2.1‖)+(‖T z.1‖+‖T z.2‖)) := by
  intro T Y
  have hd : DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2) m B := sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2) m B
  let U := testing (sensorRadius (F₀.pinned rₛ) l) x.2
  have hn := (Twin.second ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving.ae
    (d.drift_reach ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X hi)
  have h₁ : 1 ≤ A := by linarith only [hA]
  have h₂ : (τ₀) ≤ (size₀) := le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ h₁)
  have h₃ : 32770*(size₀) ≤ (window₀) := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (by positivity : 0 ≤ A^3)).trans_eq (by ring)) (Real.sqrt_nonneg _)
  have h₄ : (size₀) ≤ (window₀) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h₁ (by decide)) (Real.sqrt_nonneg _)
  have h₅ : 0 ≤ (window₀) := by positivity
  filter_upwards [d.shapePausedPair hk X hi hw nh hB hφ hm ha hf ht x.2,hn] with z hz hT hu hv
  unfold Y
  rw [d.shapeInertEvaluation,d.shapeInertEvaluation]
  refine hh.compare (passing w A (r₀) X).2.1 (T z.2) (T z.1) ?_ ?_ ?_
  · intro hx u h
    rw [(h₀).frozen_field hi hd,(h₀).frozen_field hi hd]
    apply hz.1
    rcases h with h|h
    · filter_upwards [h] with p hp
      intro he
      apply hp
      intro hy
      apply he
      exact (dist_triangle p x.1 x.2).trans
        ((add_le_add (show dist p x.1 ≤ (size₀) from hy) hx).trans
          (by linarith only [h₃,h₅]))
    exact h.mono (by linarith only [h₄,h₅])
  · intro u v hf' hg'
    exact hz.2 hu hv _ u v (hf'.mono h₄) (hg'.mono h₄)
  · intro hxy u v hf' hg'
    rw [←inner_conj_symm]
    have he : (size₀) + (τ₀) + (size₀) < dist x.2 x.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg (F₀.grid.t (i+1))]
    rw [hT hv hg' hf' he,map_zero]


end Board
end Gauge
end Critical.Shield.Method.Vary
end

import PaperAlignment.ShapeJumpFork
import Critical.SpatialRestartBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpDepthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpDepthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpDepthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
local notation "loss" => Real.exp (-H*A)

variable {G T Q : ℝ}

/-- Weight allowed on the contribution of the already selected offsets.
The other contribution depends on a single, earlier localized row. -/
def shapeLocalMotion (hk : k ≤ endIndex) (X : TangentV) (l lo D : ℕ) (H a₁ a₂ G : ℝ)
    (F : (ℕ → Ω) → ℝ) :=
  ∃ U Z : (ℕ → Ω) → ℝ,
    Bill W (sensorRadius (F₀.pinned rₛ) l) a₁ a₂ (Real.exp (-H*A)) 1 U ∧
    Nonempty (d.shapeWindowList hk X lo D Z) ∧
    ∀ᵐ z ∂ν₀, ‖F z‖ ≤ ‖U z‖ + G * ‖Z z‖

theorem shapeShiftedList (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (hk : k ≤ j+1) (hu : 1 ≤ T) {Z : (ℕ → Ω) → ℝ}
    (b : d.shapeWindowList (hk.trans h.last) X lo D Z)
    (hist : ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) (T) (d.shapeNormalizedRow hi X t)) :
    Bill W (R₀) a₁ a₂ (loss) (A^(4*D+16)*T) Z := by
  have ha : 4 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hb : 0 ≤ a₂ := (Real.exp_pos _).le.trans h.two
  have hv := zero_lt_one.trans_le hu
  have h₁ := h.one
  have hn := (Nat.cast_le.mpr hk).trans h.length
  have he := b.value
  dsimp only at he
  rw [he]
  refine Bill.motion ha h.one hb (Real.exp_pos _).le hu ?_
  refine d.shapeOffsetBill (hk.trans h.last) X b.S b.hs b.L b.measured b.x D H h.price
    h.plate hn (fun i hi => h.calibrated i (hi.trans_le hk))
    (mul_nonneg hv.le h.one) (h.two.trans (le_mul_of_one_le_left hb hu))
    (add_nonneg (mul_nonneg hv.le (Real.exp_pos _).le) (mul_nonneg hv.le (Real.exp_pos _).le))
    b.size b.near ?_ ?_
  · intro t i hi _ _
    have hi' := i.1.1.1.isLt.trans_le hk
    have hh := h.rows i.1.1.1 (b.after _ hi) (Nat.le_of_lt_succ hi') (place i.1 t)
    rw [scan_kept d X hi'] at hh
    rw [scan_kept d X i.1.1.1.isLt]
    exact hh.mono (le_mul_of_one_le_left h₁ hu)
  intro t i _ _ hl
  have hh := d.late_depth h.last h.slot hk i.1 hl
  exact hist i.1.1.1 (by omega) i.1.1.1.isLt _ _


theorem shapeShiftedRow (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (hk : k ≤ j+1) (hu : 1 ≤ T) (hg : 1 ≤ G) (hQ : 2*(G*A^(4*D+16)) ≤ Q)
    {Z : (ℕ → Ω) → ℝ}
    (b : d.shapeLocalMotion (hk.trans h.last) X l lo D H a₁ a₂ G Z)
    (hist : ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) T (d.shapeNormalizedRow hi X t)) :
    Bill W (R₀) a₁ a₂ (loss) (Q*T) Z := by
  obtain ⟨U,Y,hU,⟨b⟩,hz⟩ := b
  have ha : 1 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hb := (Real.exp_pos _).le.trans h.two
  have hr := (Real.exp_pos (-H*A)).le
  have hg' := zero_le_one.trans hg
  have hm := (d.shapeShiftedList h hk hu b hist).scale hg'
  have hc : 1 ≤ G*(A^(4*D+16)*T) :=
    one_le_mul_of_one_le_of_one_le hg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hu)
  refine ((hU.mono h.one hb hr hc).combine hm ?_).mono h.one hb hr ?_
  · filter_upwards [hz] with z hq
    simpa only [Real.norm_of_nonneg (mul_nonneg hg' (norm_nonneg _))] using hq
  rw [←mul_assoc G,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hQ (zero_le_one.trans hu)

def shapeShortRows (j l lo D : ℕ) (H a₁ a₂ G : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ t,
    d.shapeLocalMotion hk.le X l lo D H a₁ a₂ G (d.shapeNormalizedRow hk X t)

theorem shapeRowIteration (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (b : d.shapeShortRows j l lo D H a₁ a₂ G X) (hg : 1 ≤ G)
    (hQ : 2*(G*A^(4*D+16)) ≤ Q) (hq : 1 ≤ Q) {k : ℕ} (hk : k ≤ j+1) :
    ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) (Q^(k-(j-depth θ))) (d.shapeNormalizedRow hi X t) := by
  induction k with
  | zero => intro i _ hi; omega
  | succ k ih =>
    have hb := (Real.exp_pos _).le.trans h.two
    have hr := (Real.exp_pos (-H*A)).le
    have hu := ih (Nat.le_of_succ_le hk)
    intro i hi h' hi' t
    rcases (Nat.le_of_lt_succ h').eq_or_lt with he|hl
    · subst i
      have hh := d.shapeShiftedRow h (Nat.le_of_succ_le hk) (one_le_pow₀ hq) hg hQ
        (b k hi (by omega) hi' t) hu
      rw [show k+1-(j-depth θ) = k-(j-depth θ)+1 by omega,pow_succ']
      exact hh
    exact (hu i hi hl hi' t).mono h.one hb hr
      (pow_le_pow_right₀ hq (Nat.sub_le_sub_right (Nat.le_succ k) _))

def shapeNullList (hk : k ≤ endIndex) (X : TangentV) (lo D : ℕ) :
    d.shapeWindowList hk X lo D (fun _ => 0) where
  S := ∅
  hs := Finset.empty_subset _
  after := by simp
  L := fun _ _ => 0
  measured := fun _ => measurable_const
  size := by simp
  x := 0
  near := by simp
  value := by simp

theorem shapeShortRestart (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (b : d.shapeShortRows j l lo D H a₁ a₂ G X) (hg : 1 ≤ G)
    (hQ : 2*(G*A^(4*D+16)) ≤ Q) (hq : 1 ≤ Q)
    {a₁' a₂' H' : ℝ} (h₁ : Q^(depth θ+1)*a₁ ≤ a₁') (h₂ : Q^(depth θ+1)*a₂ ≤ a₂')
    (h₃ : Q^(depth θ+1)*(loss) ≤ Real.exp (-H'*A)) :
    d.shapeRestarts j l lo D H' a₁' a₂' X := by
  intro i hi hi' hk t
  have hh := d.shapeRowIteration h b hg hQ hq le_rfl i hi (Nat.lt_succ_of_le hi') hk t
  have hr := hh.mono h.one ((Real.exp_pos _).le.trans h.two) (Real.exp_pos _).le
    (pow_le_pow_right₀ hq (show j+1-(j-depth θ) ≤ depth θ+1 by omega))
  refine ⟨d.shapeNormalizedRow hk X t,_,?_,⟨d.shapeNullList hk.le X lo D⟩,?_⟩
  · unfold Bill
    simp only [one_mul]
    exact Allowance.mono hr h₁ h₂ h₃ h₃
  · exact .of_forall fun _ => by simp

variable {χ : ℝ}

/-- The whole propagation, including all recent offsets, stays within the
slack allowed by the rare-event estimate. -/
theorem shapeRowRestart (hχ : 0 < χ)
    (h : d.shapeRegister J j l lo D 16 a₁ (Real.exp ((u-15)*A)) X)
    (b : d.shapeShortRows j l lo D 16 a₁ (Real.exp ((u-15)*A)) (Real.exp (rowRate θ χ*A)) X)
    (hp : 2*(Real.exp (rowRate θ χ*A)*A^(4*D+16)) ≤ Real.exp (2*rowRate θ χ*A)) :
    d.shapeRestarts j l lo D 15 (strip χ A*a₁) (Real.exp ((u-14)*A)) X := by
  have hk := rowRate_pos hχ θ
  have ha := (F₀.pinned rₛ).pos
  have hg := mul_le_mul_of_nonneg_right (offset_le χ) ha.le
  refine d.shapeShortRestart h b (Real.one_le_exp_iff.mpr (by positivity)) hp
    (Real.one_le_exp_iff.mpr (by positivity)) ?_ ?_ ?_
  · rw [row_scale]
  · rw [row_scale,strip,← Real.exp_add,Real.exp_le_exp]
    linarith only [hg,ha]
  rw [row_scale,strip,← Real.exp_add,Real.exp_le_exp]
  linarith only [hg,ha]


end Board
end Gauge
end Critical.Shield.Method.Vary
end

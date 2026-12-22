import PaperAlignment.EarlierFocusedQuote
import PaperAlignment.EarlierFocusedFog

/-! A common restart witness carries point, separation and resampling estimates for the physical jump. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBidUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν C₀ C₁ : ℝ} {hk₀ : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))

def JumpAssessed (d : Board s w N θ M) (e : s.Shot y) (hk₀ : k < endIndex) (X : TangentV)
    (ν : ℝ) (n : ℕ) (p : PT) (z z' : ℕ → Ω) (R E Y K : ℝ) :=
  ∃ a : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower ν) k a
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) a.val).trans hk₀.le
    Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad i ∧
    rad i ≤ Real.exp y/(n₀)^ν ∧
    (∀ D γ T E' : ℝ, 0 ≤ D → 0 ≤ E' → E' ≤ 1 → E ≤ E' →
      Real.exp (-(earlierDecay q*(R/Real.exp y/10))) ≤ E' →
      Real.exp (-(γ/2*(T/Real.exp y))) ≤ E' → dist p.1 p.2 ≤ T/240 →
      d.NearInputs e 0 p.1 T (D*Real.exp (-(γ*(T/Real.exp y)))) z z' →
      ‖d.jumpEdge e hi X z p - d.jumpEdge e hi X z' p‖ ≤ focusJumpChange (earlierC q) D K*Y*E') ∧
    ∀ v, v = z ∨ v = z' →
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), d.room.self_of_nhds.Vacant v u
        (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
      ‖d.jumpEdge e hi X v p‖ ≤ 3*(earlierC q)^2*Y ∧
      (∀ r E' : ℝ, Real.exp y ≤ r → r ≤ A^2*Real.exp y → r ≤ dist p.1 p.2 →
        Real.exp (-A) ≤ E' → E' ≤ 1 → Real.exp (-(earlierDecay q*(r/Real.exp y/10))) ≤ E' →
        ‖d.jumpEdge e hi X v p‖ ≤ 9*(earlierC q)^2*Y*E') ∧
      ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
        Reading.report (d.point e).positive (d.pointRow e hl X v) p =
        d.pointOld e hi X v p - Reading.jump (d.point e) v
          (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
          ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p

theorem jump_assess {hk₀ : k < endIndex} {e : s.Shot y} {X : TangentV} {T : (ℕ → Ω) → ℝ}
    (hs : Alarm.Thermal.Slender y) (hR : 0 ≤ R) (hS : R ≤ A^2*Real.exp y)
    (hE : Real.exp (-A) ≤ E)
    (h : d.FocusRealized e hk₀ X ν n p p.2 z z' R E Z G L C₀ C₁)
    (ht : ∀ v, v = z ∨ v = z' → ∀ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk₀.le
      d.jumpMist y hi X v ≤ ‖T v‖ * Real.exp (-A)) :
    d.JumpAssessed e hk₀ X ν n p z z' R E
      (‖focusGrowth q.setup.M G L C₀ n‖*‖Z‖+(‖T z‖+‖T z'‖))
      ‖focusChange q.setup.M G L C₁ n‖ := by
  obtain ⟨j,hl,hu,_,hd,hv⟩ := h
  let i := candidate θ (chosenPower ν) k j
  have hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk₀.le
  let g := focusGrowth q.setup.M G L C₀ n
  let c := focusChange q.setup.M G L C₁ n
  let Y := ‖g‖*‖Z‖+(‖T z‖+‖T z'‖)
  have hc : 0 ≤ c := by unfold c focusChange;rw [pow_mul];positivity
  have hY : 0 ≤ Y := by unfold Y;positivity
  have hg : g*Z ≤ Y := by
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [←norm_mul,Real.norm_eq_abs]
    exact le_abs_self _
  have h₁ (v) (h : v = z ∨ v = z') : ‖T v‖ ≤ Y := by
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rcases h with rfl | rfl
    · exact le_add_of_nonneg_right (norm_nonneg _)
    exact le_add_of_nonneg_left (norm_nonneg _)
  have h₂ (v) (h : v = z ∨ v = z') (E' : ℝ) (he : Real.exp (-A) ≤ E') :
      d.jumpMist y hi X v ≤ Y*E' :=
    (ht v h j).trans (mul_le_mul (h₁ v h) he (Real.exp_pos _).le hY)
  have h₃ (v) (h : v = z ∨ v = z') :=
    jump_scaled (e:=e) ((hv v h).2.1 _ le_rfl) hg
  refine ⟨j,hl,hu,?_,?_⟩
  · intro D γ T' E' hD hE' he hd' hδ hγ hp hn
    rw [Real.norm_of_nonneg (show 0 ≤ focusChange q.setup.M G L C₁ n from hc)]
    exact jump_edge_local hY hR hS hD hc hE' he hδ hγ hp hn
      (fun v h => ⟨h₃ v h,h₂ v h _ (hE.trans hd')⟩)
      (jump_scaled_change (e:=e) (hd _ le_rfl) hg hY hc ((Real.exp_pos _).le.trans hE) hd')
  intro v hw
  have ha := Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.pos.le)
  refine ⟨(hv v hw).1,jump_edge_size hs hY (h₃ v hw) ((h₂ v hw 1 ha).trans_eq (mul_one Y)),
    ?_,(hv v hw).2.2⟩
  intro r E' hr hr' hd he he' hδ
  exact jump_edge_separated hs hY hr hr' hd ((Real.exp_pos _).le.trans he) he' hδ
    (h₃ v hw) (h₂ v hw _ he)

end Board
end Gauge
end Critical.Shield.Method.Vary
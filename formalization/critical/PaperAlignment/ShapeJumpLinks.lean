import PaperAlignment.ShapeJumpTerms
import PaperAlignment.ShapeJumpTickets
import Critical.AnnulusFrozenItem
import Critical.SpatialRestartRow
import PaperAlignment.ShapeJumpCube

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpLinksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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

local instance shapeJumpLinksSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpLinksBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

theorem shapeRecentExact (hk : k ≤ endIndex) (X : TangentV) (i : ℕ)
    (hl : l < (F₀.pinned rₛ).grid.k) (hp : RateProbes (F₀.pinned rₛ) K) :
    ∀ᵐ z ∂ν₀, ∀ x, d.shapeRecent hk X i l z x = scaling w A (r₀) X *
      ‖∫ t, ∑ p ∈ d.batch hk (pause (F₀.pinned rₛ) N θ k i),
        d.sensorLine hl hp z x ((shapeMotion d hk X).perturb.term t p z)‖ := by
  let r := pause (F₀.pinned rₛ) N θ k i
  have hi := pause_le (F₀.pinned rₛ) N θ k i
  filter_upwards [d.shapePrefixAverage hi hk X, d.shapeTermIntegrable hk X] with z hz ht
  intro x
  let T := d.sensorLine hl hp z x
  let F := (shapeMotion d hk X).perturb
  have hu : Integrable (fun t => ∑ p ∈ d.batch hk r, F.term t p z) volume :=
    integrable_finset_sum _ (fun p h => ht p (Finset.mem_filter.mp h).1)
  have he : T ((shapeMotion d hk X).perturb.average volume z -
      (shapeMotion d (hi.trans hk) X).perturb.average volume z) =
      ∫ t, ∑ p ∈ d.batch hk r, T (F.term t p z) := by
    rw [hz, ← T.integral_comp_comm hu]
    simp only [map_sum]
  have hs : (h₀).frozenVectorRate l z 0 ((shapeMotion d hk X).frozen l z -
      (shapeMotion d (hi.trans hk) X).frozen l z) x =
      T ((shapeMotion d hk X).perturb.average volume z -
        (shapeMotion d (hi.trans hk) X).perturb.average volume z) := by
    unfold T sensorLine
    rw [ContinuousLinearMap.comp_apply, map_sub]
    rfl
  let c := scaling w A (r₀) X
  have hc : 0 ≤ c := (Shot.factor_pos _ _ _ _).le
  let V := (shapeMotion d hk X).frozen l z - (shapeMotion d (hi.trans hk) X).frozen l z
  have ht' : fedValue d hk X l z - fedValue d (hi.trans hk) X l z = c • V := by
    change normalization A (r₀) w.2.1.2.1 X • (shapeMotion d hk X).response l z -
      normalization A (r₀) w.2.1.2.1 X • (shapeMotion d (hi.trans hk) X).response l z = _
    rw [d.shapeFactor_eq,← smul_sub,← (shapeMotion d hk X).frozen_eq,← (shapeMotion d (hi.trans hk) X).frozen_eq]
    rfl
  unfold shapeRecent
  rw [ht']
  change ‖(h₀).frozenLinear hl hp z x (c • V)‖ = _
  rw [map_smul,_root_.norm_smul,Real.norm_of_nonneg hc]
  exact congrArg (fun y => c*‖y‖) (hs.trans he)

local notation "law₁" => d.pointLaw k
theorem shapeHitPrice (hk : k ≤ endIndex) (X : TangentV) (hi : lo ≤ i)
    (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (H : ℝ) (x : UnitTorus) :
    d.shapeNextCost hk X l lo D a₁ a₂ H
      (fun z => A^D * d.shapeHitSum hk X i D x z) := by
  refine ⟨fun _ => 0,d.shapeHitSum hk X i D x,?_,⟨d.shapeHitList hk X hi D x⟩,?_⟩
  · have hz := RawMajor.zero W (sensorRadius (F₀.pinned rₛ) l) 128
    have hu : Allowance W (sensorRadius (F₀.pinned rₛ) l) 128 (fun _ => 0) 0 0 0 0 :=
      Allowance.of_raw hz (.of_forall fun _ => le_rfl)
    exact hu.mono (by simpa) (by simpa) (by positivity) (by positivity)
  have hA : 0 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  exact .of_forall fun z => by simp [norm_mul,Real.norm_of_nonneg (pow_nonneg hA D)]

local notation "stop" => pause (F₀.pinned rₛ) N θ k i

/-- Operator norm and support estimates need only be proved on the
individual fresh directions, before averaging over the translated grids. -/
def shapeEachRate (hk : k ≤ endIndex) (X : TangentV) (hl : l < (F₀.pinned rₛ).grid.k)
    (hp : RateProbes (F₀.pinned rₛ) K) (i D : ℕ) (E : Set (ℕ → Ω)) :=
  ∀ x, ∀ᵐ z ∂law₁, z ∉ E → ∀ᵐ t ∂(volume : Measure UnitTorus),
    ∀ p ∈ d.batch hk (pause (F₀.pinned rₛ) N θ k i),
    let U := (shapeMotion d hk X).perturb.term t p z
    ‖d.sensorLine hl hp z x U‖ ≤ A^D * (hits D x t p * ‖U‖)

theorem shapeEachRateBound (hk : k ≤ endIndex) (hl : l < (F₀.pinned rₛ).grid.k) (hp : RateProbes (F₀.pinned rₛ) K)
    (hr : d.shapeEachRate hk X hl hp i D E) (x : UnitTorus) (hσ : 0 ≤ σ₀) :
    ∀ᵐ z ∂law₁, z ∉ E → ‖d.shapeRecent hk X i l z x‖ ≤
      σ₀ * ‖A^D * d.shapeHitSum hk X (stop) D x z‖ := by
  filter_upwards [hr x,ae_restrict_of_ae (d.shapeRecentExact hk X i hl hp),
    ae_restrict_of_ae (d.shapeHitsIntegrable hk X D x)] with z hz ht hu
  intro he
  rw [ht x,norm_mul,Real.norm_of_nonneg hσ,norm_norm]
  refine mul_le_mul_of_nonneg_left (?_ : _ ≤ ‖A^D * d.shapeHitSum hk X (stop) D x z‖) hσ
  refine le_trans ?_ (Real.le_norm_self _)
  rw [shapeHitSum,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hu (stop)).const_mul _) ?_
  filter_upwards [hz he] with t hp'
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => hp' p hp)

theorem shapeHitTicket (hk : k ≤ endIndex) (hl : l < (F₀.pinned rₛ).grid.k) (hp : RateProbes (F₀.pinned rₛ) K)
    (hr : d.shapeEachRate hk X hl hp i D E) (hσ : 0 ≤ σ₀) (hi : lo ≤ stop)
    (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (H : ℝ) (x : UnitTorus) :
    ∃ Z, d.shapeNextCost hk X l lo D a₁ a₂ H Z ∧
      ∀ᵐ z ∂law₁, z ∉ E → ‖d.shapeRecent hk X i l z x‖ ≤ σ₀ * ‖Z z‖ :=
  ⟨_,d.shapeHitPrice hk X hi ha hb H x,d.shapeEachRateBound hk hl hp hr x hσ⟩


local notation "π₀" => coord (endLevel+1)

def shapeEarlierSlice (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (x : UnitTorus)
    (z : ℕ → Ω) : ℝ :=
  let p := (F₀.pinned rₛ).scheduled d.fit d.small hk
  d.cubeProbe hk x
    ((∫ b, d.shapeRow hk X b ∂ν₀) -
      fedRow p (h₀) (fedValue d (hi.trans hk) X (level (F₀.pinned rₛ) N θ k)) (r₀) X z) /
    scaling w A (r₀) X

private theorem shapeFedSplit (hk : k ≤ endIndex) (X : TangentV)
    (z : ℕ → Ω) (T : Op) (U : (ℕ → Ω) → Op) :
    let p := (F₀.pinned rₛ).scheduled d.fit d.small hk
    T - fedRow p (h₀) U (r₀) X z =
      T - fedRow p (h₀) 0 (r₀) X z + p.rowEffect (h₀) z (U z) := by
  intro p
  rw [fedRow,fedRow,Shot.sandwich,Shot.sandwich,Pi.zero_apply,add_zero,add_mul,←add_assoc,
    mul_add,smul_add]
  simp only [Complex.ofReal_neg,neg_smul]
  simp only [sub_eq_add_neg, neg_add, neg_neg, ← add_assoc]
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem shapeSplitCenter (Q : Op →L[ℝ] ℝ) (R : Op →L[ℝ] Op)
    (U : D₀ →L[ℝ] Op) (T V : Op) (x y : D₀) {σ : ℝ} (hσ : 0 < σ) :
    Q (T + R (σ • U x) - V)/σ =
      Q (T + R (σ • U y) - V)/σ + ((Q.comp R).comp U) (x-y) := by
  simp only [map_sub,map_add,map_smul,ContinuousLinearMap.comp_apply,smul_eq_mul]
  field_simp
  ring

theorem shapeRowDifference (hk : k < endIndex) (hi : i ≤ k) (X : TangentV) (x : UnitTorus)
    (z : ℕ → Ω) :
    d.shapeNormalizedRow hk X x z = d.shapeEarlierSlice hk.le hi X x z + d.shortLine hk.le x z
      ((shapeMotion d hk.le X).perturb.average volume z -
        (shapeMotion d (hi.trans hk.le) X).perturb.average volume z) := by
  let p := (F₀.pinned rₛ).scheduled d.fit d.small hk.le

  let R := (h₀).jointRate (coord ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)+1)) (level (F₀.pinned rₛ) N θ k) z
  let T := ∫ b, d.shapeRow hk.le X b ∂ν₀
  let U := fedValue d hk.le X (level (F₀.pinned rₛ) N θ k)
  let V := fedValue d (hi.trans hk.le) X (level (F₀.pinned rₛ) N θ k)
  change d.cubeProbe hk.le x (T - fedRow p (h₀) U (r₀) X z) / (Shot.factor A (r₀) w.2.1.2.1 X) =
    d.cubeProbe hk.le x (T - fedRow p (h₀) V (r₀) X z) / (Shot.factor A (r₀) w.2.1.2.1 X) + _
  rw [d.shapeFedSplit hk.le X z T U,d.shapeFedSplit hk.le X z T V]
  have hU : U z = (Shot.factor A (r₀) w.2.1.2.1 X) • R ((shapeMotion d hk.le X).perturb.average volume z) := by
    rw [←d.shapeFactor_eq X]
    rfl
  have hV : V z = (Shot.factor A (r₀) w.2.1.2.1 X) • R ((shapeMotion d (hi.trans hk.le) X).perturb.average volume z) := by
    rw [←d.shapeFactor_eq X]
    rfl
  rw [hU,hV]
  have he := shapeSplitCenter (d.cubeProbe hk.le x) (p.rowEffect (h₀) z) R
    (T - fedRow p (h₀) 0 (r₀) X z) 0
    ((shapeMotion d hk.le X).perturb.average volume z)
    ((shapeMotion d (hi.trans hk.le) X).perturb.average volume z)
    (Shot.factor_pos A (r₀) w.2.1.2.1 X)
  simp only [sub_zero] at he
  exact he

theorem shapeRowSplit (hk : k < endIndex) (hi : i ≤ k) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ x, d.shapeNormalizedRow hk X x z =
      d.shapeEarlierSlice hk.le hi X x z + ∫ t, ∑ e ∈ d.batch hk.le i,
        d.shortLine hk.le x z ((shapeMotion d hk.le X).perturb.term t e z) := by
  filter_upwards [d.shapePrefixAverage hi hk.le X, d.shapeTermIntegrable hk.le X] with z hz ht
  intro x
  let T := d.shortLine hk.le x z
  let F := (shapeMotion d hk.le X).perturb
  have hu : Integrable (fun t => ∑ e ∈ d.batch hk.le i, F.term t e z) volume :=
    integrable_finset_sum _ (fun e h => ht e (Finset.mem_filter.mp h).1)
  rw [d.shapeRowDifference hk hi X x z,hz,← T.integral_comp_comm hu]
  simp only [map_sum,T,F]


end Board
end Gauge
end Critical.Shield.Method.Vary
end

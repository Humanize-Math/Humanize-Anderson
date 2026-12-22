import PaperAlignment.ShapeJumpLinks
import Critical.SpatialRestartRows
import PaperAlignment.ShapeJumpDepth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpRowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpRowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
variable {lo D : ℕ}
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
local notation "loss" => Real.exp (-H*A)


/-- The nonlocal error is priced against the total norm of the actual
summands, before cancellation in the auxiliary coordinates. -/
def shapeBatchSize (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) (z : ℕ → Ω) : ℝ :=
  ∫ t, ∑ e ∈ d.batch hk i, ‖(shapeMotion d hk X).perturb.term t e z‖

variable {G : ℝ}

def shapeShortResponse (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ)
    (x : UnitTorus) (E : Set (ℕ → Ω)) (G ε : ℝ) :=
  ∀ᵐ z ∂ν₀, z ∉ E →
    ‖d.shortLine hk x z‖ ≤ G ∧
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ e ∈ d.batch hk i, hits D x t e = 0 →
      let Y := (shapeMotion d hk X).perturb.term t e z
      ‖d.shortLine hk x z Y‖ ≤ ε * ‖Y‖

theorem shapeBatchPrice (hk : k < endIndex) (hi : i ≤ k) (x : UnitTorus)
    (hg : 0 ≤ G) (he : 0 ≤ ε)
    (b : d.shapeShortResponse hk.le X i D x E G ε) :
    ∀ᵐ z ∂ν₀, z ∉ E → ‖d.shapeNormalizedRow hk X x z‖ ≤
      ‖d.shapeEarlierSlice hk.le hi X x z‖ + ε * ‖d.shapeBatchSize hk.le X i z‖ +
      G * ‖d.shapeHitSum hk.le X i D x z‖ := by
  filter_upwards [d.shapeRowSplit hk hi X,d.shapeHitsIntegrable hk.le X D x,
    d.shapeTermIntegrable hk.le X,b] with z hz ht ht' hb
  intro hu
  obtain ⟨hb,hm⟩ := hb hu
  have hh : Integrable (fun t => ∑ e ∈ d.batch hk.le i,
      ‖(shapeMotion d hk.le X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht' e (Finset.mem_filter.mp h).1).norm)
  rw [hz x,add_assoc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) he)
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hg))))
  rw [shapeBatchSize,shapeHitSum,← integral_const_mul,← integral_const_mul G,
    ← integral_add (hh.const_mul ε) ((ht i).const_mul G)]
  refine norm_integral_le_of_norm_le ((hh.const_mul ε).add ((ht i).const_mul G)) ?_
  filter_upwards [hm] with t hs
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he' => ?_)
  by_cases hm : hits D x t e = 0
  · rw [hm,zero_mul,mul_zero,add_zero]
    exact hs e he' hm
  have hv : hits D x t e = 1 := by
    unfold hits at hm ⊢
    split
    · rfl
    · rename_i h; exact (hm (if_neg h)).elim
  rw [hv,one_mul]
  exact ((d.shortLine hk.le x z).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg he (norm_nonneg _))))

theorem shapeBatchTotal (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) {p : ℕ}
    (hp : p ≠ 0) (ha : annularGain A p ≤ Real.exp (13*A)) :
    Bound ν₀ (2*p) (d.shapeBatchSize hk X i) (Real.exp (23*A)) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  let u := shapeMotion d hk X
  let b := scan (motionRows d X k) N θ k
  have hh : ∀ a t, Bound ν₀ (2*p) (b.G a t) (Real.exp (10*A)) := by
    intro a t
    have hm : Measurable (b.G a t) := (b.measured a).comp measurable_prodMk_left
    refine (Bound.constant (μ:=ν₀) (p:=2*p)
      (Real.norm_of_nonneg (Real.exp_pos (10*A)).le).le).major hm.aestronglyMeasurable ?_
    exact .of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact b.bound a t z
  have he := b.absolute_batch W ((h₀).channels ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)))
    (ρ:=(volume : Measure UnitTorus)) (u.pairs.stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))) hp
    (Real.exp_pos _).le hh (d.batch hk i) (Finset.filter_subset _ _)
  refine he.mono ((mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  ring_nf

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)

theorem shapeRowCeilingFull (hk : k < endIndex) (hi : i ≤ k) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) :
    ∀ᵐ z ∂ν₀, ‖d.shapeNormalizedRow hk X x z‖ ≤
      ‖d.shapeEarlierSlice hk.le hi X x z‖ + crude * ‖d.shapeBatchSize hk.le X i z‖ := by
  filter_upwards [d.shapeRowSplit hk hi X,d.shapeTermIntegrable hk.le X] with z hz ht
  have hh : Integrable (fun t => ∑ e ∈ d.batch hk.le i,
      ‖(shapeMotion d hk.le X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  rw [hz x]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (Real.exp_pos _).le)))
  rw [shapeBatchSize,←integral_const_mul]
  refine norm_integral_le_of_norm_le (hh.const_mul _) (.of_forall fun t => ?_)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ =>
    ((d.shortLine hk.le x z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hu z) (norm_nonneg _)))

def shapeHiddenBatch (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) (E : Set (ℕ → Ω)) (z : ℕ → Ω) :=
  (small)*‖d.shapeBatchSize hk X i z‖ + (crude)*‖E.indicator (d.shapeBatchSize hk X i) z‖

theorem shapeHiddenBatchBound (hk : k ≤ endIndex) (X : TangentV) (i : ℕ)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A))) :
    Bound ν₀ 128 (d.shapeHiddenBatch hk X i E) (Real.exp (-16*A)/2) := by
  have ha : Bound ν₀ 256 (d.shapeBatchSize hk X i) (Real.exp (23*A)) :=
    d.shapeBatchTotal hk X i (by decide : (128:ℕ) ≠ 0) hn
  have hh := ((ha.limit (by decide : 128 ≤ 256)).norm.scale (small)).add
    (((ha.short E he).indicator hm).norm.scale (crude)) (by decide)
  refine hh.mono ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,
    show -42*A+23*A = -19*A by ring,
    show (historyExponent m+21)*A+(23*A+-((historyExponent m+63)*A)) = -19*A by ring,
    show -16*A = -19*A+3*A by ring,Real.exp_add]
  have hu : 4 ≤ Real.exp (3*A) := by linarith only [(F₀.pinned rₛ).large,Real.add_one_le_exp (3*A)]
  linarith only [mul_le_mul_of_nonneg_left hu (Real.exp_pos (-19*A)).le]

local notation "ε₀" => Real.exp (-16*A)



/-- The noise change is local up to a single integrable error. The latter is
small without requiring any smoothness of the discarded event. -/
theorem shapeRowVisible (hk : k < endIndex) (hi : i ≤ k) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (b : d.shapeShortResponse hk.le X i D x E G (small)) :
    ∀ᵐ z ∂ν₀, ‖d.shapeNormalizedRow hk X x z‖ ≤
      ‖d.shapeEarlierSlice hk.le hi X x z‖ + d.shapeHiddenBatch hk.le X i E z +
      G * ‖d.shapeHitSum hk.le X i D x z‖ := by
  filter_upwards [d.shapeRowCeilingFull (X:=X) hk hi x hu,
    d.shapeBatchPrice hk hi x hg (Real.exp_pos _).le b] with z hz ht
  unfold shapeHiddenBatch
  by_cases he : z ∈ E
  · rw [indicator_of_mem he]
    exact hz.trans ((add_le_add le_rfl (le_add_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))).trans
        (le_add_of_nonneg_right (mul_nonneg hg (norm_nonneg _))))
  rw [indicator_of_not_mem he,norm_zero,mul_zero,add_zero]
  exact ht he

theorem shapeRowLocalized (hk : k < endIndex) (hi : i ≤ k) (hl : lo ≤ i)
    (x : UnitTorus) (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)))
    (b : d.shapeShortResponse hk.le X i D x E G (small))
    (h : Allowance W (R₀) 128 (d.shapeEarlierSlice hk.le hi X x)
      a₁ a₂ (ε₀) ((ε₀)/2)) :
    d.shapeLocalMotion hk.le X l lo D 16 a₁ a₂ G (d.shapeNormalizedRow hk X x) := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  let U z := ‖F (Pieces.project W z)‖ + ‖Q z‖ + d.shapeHiddenBatch hk.le X i E z
  refine ⟨U,_,?_,⟨d.shapeHitList hk.le X hl D x⟩,?_⟩
  · have hb := hQ.norm.add (d.shapeHiddenBatchBound hk.le X i hn hm he) (by decide)
    rw [add_halves] at hb
    unfold Bill
    simp only [one_mul]
    refine ⟨F,_,hF,hb,.of_forall fun z => ?_⟩
    unfold U
    rw [add_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_norm _).le le_rfl)
  filter_upwards [d.shapeRowVisible hk hi x hu hg b,hh] with z hz hz'
  exact hz.trans (add_le_add ((add_le_add hz' le_rfl).trans (Real.le_norm_self _)) le_rfl)

local notation "π₀" => coord (endLevel+1)

variable {χ : ℝ}

/-- The earlier projection and the linear response to the new noise are
tested separately. The projection retains the actual centering operator. -/
def shapeRowCheck (hk : k < endIndex) (X : TangentV) (l lo D : ℕ)
    (u a₁ χ : ℝ) (x : UnitTorus) :=
  ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k, ∃ E, MeasurableSet E ∧
    (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
    d.shapeShortResponse hk.le X i D x E (Real.exp (rowRate θ χ*A)) (Real.exp (-42*A)) ∧
    Allowance W (sensorRadius (F₀.pinned rₛ) l) 128 (d.shapeEarlierSlice hk.le hi X x)
      a₁ (Real.exp ((u-15)*A)) (ε₀) ((ε₀)/2)

def shapeRowChecks (j l lo D : ℕ) (u a₁ χ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x, d.shapeRowCheck hk X l lo D u a₁ χ x

theorem shapeRestartChecked
    (h : d.shapeRegister J j l lo D 16 a₁ (Real.exp ((u-15)*A)) X)
    (hχ : 0 < χ)
    (hp : 2*(Real.exp (rowRate θ χ*A)*A^(4*D+16)) ≤ Real.exp (2*rowRate θ χ*A))
    (hu : rowCost β M N ≤ Real.exp (5*A))
    (hn : annularGain A 128 ≤ Real.exp (13*A))
    (hg : ∀ l ≤ (F₀.pinned rₛ).grid.k, (Room.motionBudget (F₀.pinned rₛ):ℝ)*
      ‖(h₀).combined (π₀) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (b : d.shapeRowChecks j l lo D u a₁ χ X) :
    d.shapeRestarts j l lo D 15 (strip χ A*a₁) (Real.exp ((u-14)*A)) X := by
  refine d.shapeRowRestart hχ h ?_ hp
  intro k hk hk' hk₀ x
  obtain ⟨i,hl,hi,E,hm,he,hb,hc⟩ := b k hk hk' hk₀ x
  exact d.shapeRowLocalized hk₀ hi hl x (d.shortLine_crude hk₀.le hu hg x)
    (Real.exp_pos _).le hn hm he hb hc


end Board
end Gauge
end Critical.Shield.Method.Vary
end

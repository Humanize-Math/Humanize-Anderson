import PaperAlignment.ShapeJumpRows
import Critical.TransitArcGreenLoose

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpChoicesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpChoicesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpChoicesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)
variable {G : ℝ}

theorem shapeResponseSubset {hk : k ≤ endIndex} {x : UnitTorus} (h : lo ≤ i)
    (b : d.shapeShortResponse hk X lo D x E G ε) :
    d.shapeShortResponse hk X i D x E G ε := by
  filter_upwards [b] with z hz
  intro hi
  exact ⟨(hz hi).1,(hz hi).2.mono fun _ hr e he => hr e (d.batch_subset hk h he)⟩

theorem shapeBatchMono (hk : k ≤ endIndex) (X : TangentV) (lo D : ℕ)
    (x : UnitTorus) (E : Set (ℕ → Ω)) :
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo,
      d.shapeHiddenBatch hk X i E z ≤ d.shapeHiddenBatch hk X lo E z ∧
      ‖d.shapeHitSum hk X i D x z‖ ≤ ‖d.shapeHitSum hk X lo D x z‖ := by
  filter_upwards [d.shapeTermIntegrable hk X,d.shapeHitsIntegrable hk X D x] with z ht hh
  intro i hi
  have hb (i : ℕ) : Integrable (fun t => ∑ e ∈ d.batch hk i,
      ‖(shapeMotion d hk X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  have hc : ‖d.shapeBatchSize hk X i z‖ ≤ ‖d.shapeBatchSize hk X lo z‖ := by
    refine le_trans ?_ (Real.le_norm_self _)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d.shapeBatchSize hk X i z from
      integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))]
    exact integral_mono (hb i) (hb lo) fun _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (d.batch_subset hk hi) (fun _ _ _ => norm_nonneg _)
  have he : ‖E.indicator (d.shapeBatchSize hk X i) z‖ ≤ ‖E.indicator (d.shapeBatchSize hk X lo) z‖ := by
    by_cases hz : z ∈ E
    · simpa only [indicator_of_mem hz] using hc
    simp only [indicator_of_not_mem hz,le_refl]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le),?_⟩
  have hn (t : UnitTorus) (p : Links N A θ k) : 0 ≤ hits D x t p := by
    unfold hits;split <;> norm_num
  refine le_trans ?_ (Real.le_norm_self _)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d.shapeHitSum hk X i D x z from
    integral_nonneg fun t => Finset.sum_nonneg fun p _ => mul_nonneg (hn t p) (norm_nonneg _))]
  exact integral_mono (hh i) (hh lo) fun t =>
    Finset.sum_le_sum_of_subset_of_nonneg (d.batch_subset hk hi)
      (fun p _ _ => mul_nonneg (hn t p) (norm_nonneg _))

/-- The probability-one set is common to all earlier indices. A sample
can choose any one of them after the estimate has been proved. -/
theorem shapeRowAlternatives (hk : k < endIndex) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (b : d.shapeShortResponse hk.le X lo D x E G (small)) :
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo, ∀ hi : i ≤ k, ‖d.shapeNormalizedRow hk X x z‖ ≤
      ‖d.shapeEarlierSlice hk.le hi X x z‖ + d.shapeHiddenBatch hk.le X lo E z +
      G * ‖d.shapeHitSum hk.le X lo D x z‖ := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases hv : lo ≤ i ∧ i ≤ k
  · filter_upwards [d.shapeBatchMono hk.le X lo D x E,
      d.shapeRowVisible hk hv.2 x hu hg (d.shapeResponseSubset hv.1 b)] with z hz hh
    exact fun _ _ => hh.trans (add_le_add (add_le_add le_rfl (hz i hv.1).1)
      (mul_le_mul_of_nonneg_left (hz i hv.1).2 hg))
  exact .of_forall fun _ h h' => (hv ⟨h,h'⟩).elim

def shapeSelected (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) (x : UnitTorus) (ρ a₁ a₂ : ℝ) :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F a₁ a₂ (ε₀) ∧ Bound ν₀ 128 Q ((ε₀)/2) ∧
    ∀ᵐ z ∂ν₀, ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖d.shapeEarlierSlice hk hi X x z‖ ≤ ‖F (Pieces.project W z)‖ + ‖Q z‖

def shapeSelectedHistory (j l lo : ℕ) (u a₁ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    d.shapeSelected hk.le X lo x (sensorRadius (F₀.pinned rₛ) l) a₁ (Real.exp ((u-15)*A))

theorem shapeLooseBatch (hk : k ≤ endIndex) (X : TangentV) (i : ℕ)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A))) :
    Bound ν₀ 128 (d.shapeHiddenBatch hk X i E) (Real.exp (-16*A)/2) := by
  have ha : Bound ν₀ 256 (d.shapeBatchSize hk X i) (Real.exp (23*A)) :=
    d.shapeBatchTotal hk X i (by decide : (128:ℕ) ≠ 0) hn
  have hh := ((ha.limit (by decide : 128 ≤ 256)).norm.scale (small)).add
    (((ha.short E he).indicator hm).norm.scale (crude)) (by decide)
  refine hh.mono ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,
    show -42*A+23*A = -19*A by ring,
    show (historyExponent m+21)*A+(23*A+-((historyExponent m+61)*A)) = -17*A by ring,
    show -16*A = -17*A+A by ring,Real.exp_add]
  have hu : 4 ≤ Real.exp A := by
    have hh : 2 ≤ Real.exp (A/2) := by linarith only [(F₀.pinned rₛ).large,Real.add_one_le_exp (A/2)]
    nth_rw 1 [show A = A/2 + A/2 by ring]
    rw [Real.exp_add]
    nlinarith only [hh]
  have hv : Real.exp (-19*A) ≤ Real.exp (-17*A) :=
    Real.exp_le_exp.mpr (by linarith only [(F₀.pinned rₛ).pos])
  linarith only [hv,mul_le_mul_of_nonneg_left hu (Real.exp_pos (-17*A)).le]


theorem shapeLooseLocal (hk : k < endIndex)
    (x : UnitTorus) (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A)))
    (b : d.shapeShortResponse hk.le X lo D x E G (small))
    (h : d.shapeSelected hk.le X lo x (R₀) a₁ a₂) :
    d.shapeLocalMotion hk.le X l lo D 16 a₁ a₂ G (d.shapeNormalizedRow hk X x) := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  let U z := ‖F (Pieces.project W z)‖ + ‖Q z‖ + d.shapeHiddenBatch hk.le X lo E z
  refine ⟨U,_,?_,⟨d.shapeHitList hk.le X (le_refl lo) D x⟩,?_⟩
  · have hb := hQ.norm.add (d.shapeLooseBatch hk.le X lo hn hm he) (by decide)
    rw [add_halves] at hb
    unfold Bill
    simp only [one_mul]
    refine ⟨F,_,hF,hb,.of_forall fun z => ?_⟩
    unfold U
    rw [add_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_norm _).le le_rfl)
  filter_upwards [d.shapeRowAlternatives hk x hu hg b,hh] with z hz hz'
  obtain ⟨i,hi,hℓ,hq⟩ := hz'
  exact (hz i hi hℓ).trans (add_le_add ((add_le_add hq le_rfl).trans (Real.le_norm_self _)) le_rfl)


theorem shapeGreenSelected (hk : k < endIndex) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude))
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A)))
    (b : d.shapeShortResponse hk.le X lo D x E (A^D) (small))
    (h : d.shapeSelected hk.le X lo x (R₀) a₁ a₂) :
    d.shapeNextCost hk.le X l lo D a₁ a₂ 15 (d.shapeNormalizedRow hk X x) := by
  obtain ⟨U,Z,hU,hZ,hz⟩ := d.shapeLooseLocal hk x hu (pow_nonneg (F₀.pinned rₛ).pos.le D) hn hm he b h
  refine ⟨U,Z,?_,hZ,hz⟩
  have hh : Real.exp (-16*A) ≤ Real.exp (-15*A) := Real.exp_le_exp.mpr (by linarith only [(F₀.pinned rₛ).pos])
  unfold Bill at hU ⊢
  simp only [one_mul] at hU ⊢
  exact Allowance.mono hU le_rfl le_rfl hh hh


end Board
end Gauge
end Critical.Shield.Method.Vary
end

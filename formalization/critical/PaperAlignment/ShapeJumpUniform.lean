import PaperAlignment.ShapeJumpActive
import PaperAlignment.ShapeDriftSurvey
import Critical.SpatialWindowAgent
import Critical.TangentSlotStrict
import Critical.MeterSensorRadius

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpUniformSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpUniformBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

open Alarm.OffBall Alarm.Selection
theorem shapeUniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : shapeProbeWidth W q B m.H K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hc : SegmentClipping W φ ψ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {χ : ℝ}, 0 < χ → ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r : Icc (0:ℝ) 1} {x : State} {θ M : ℝ}
      (b : Board (F.pinned r) (-A,x,0) A θ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r).rolling A x) P (-A/100) (2*R) → ∀ {k}, k ≤ Tangent.Radii.count A A θ →
      ∃ (hK : RateProbes (F.pinned r) K) (T : Set (ℕ → Ω)), MeasurableSet T ∧
        (ν₀).real T ≤ Real.exp (-256*((historyExponent m+64)*A)) ∧ b.UniformGradient k hK χ T := by
  filter_upwards [shape_energy_prefix W φ ψ m hB family K hw hL hc hT hh hδ hβ] with R ha J χ hχ
  obtain ⟨n,γ,c,C,hγ,hγ',_,_,he⟩ := ha J (half_pos (offset_pos hχ))
  filter_upwards [he,Method.meshes hL q.setup,Room.shape_prefix_costs (W:=W) (B:=B) φ ψ m K hγ hγ'
      (le_max_right 0 (historyExponent m+22)) n] with A he hm hd F r x θ M b hP hS k hk
  let a := F.pinned r
  let g := b.room.self_of_nhds
  obtain ⟨h₁,F',hF,hF',hv⟩ := he b hP hS hk
  have hK : RateProbes a K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (a.grid.pos _)) ?_ zero_lt_one y _)
      (hm a.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(a.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  refine ⟨hK,F',hF,hF',?_⟩
  have hc := hd (v:=r) g (neg_neg A).ge h₁ hK (coord (a.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)
  filter_upwards [ae_restrict_mem (g.frozenSafe_meas h₁),ae_restrict_of_ae hc] with z hz ht he'
  exact (ht (g.frozenSafe_good hz) (hv z he').2.1).1

variable {χ : ℝ}
theorem shapeUnion {T : Set (ℕ → Ω)}
    {hp : RateProbes (F₀.pinned rₛ) K} (h : d.FrozenSurvey k f n u χ c E)
    (hc : historyExponent m+53 ≤ c)
    (ht : MeasurableSet T) (ht' : (ν₀).real T ≤ Real.exp (-256*((historyExponent m+64)*A)))
    (hg : d.UniformGradient k hp χ T) :
    d.FrozenSurvey k f n u χ (historyExponent m+52) (E ∪ T) ∧
      d.UniformGradient k hp χ (E ∪ T) := by
  refine ⟨⟨h.activation,h.measurable.union ht,?_,fun z hz => h.compact z
    (fun hx => hz (.inl hx)),h.cells⟩,?_⟩
  · have hs : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+64)*A)) := by
      refine h.tail.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_right (by linarith only [hc]) F₀.pos.le) (by norm_num)
    refine (measureReal_union_le _ _).trans ((add_le_add hs ht').trans ?_)
    rw [←two_mul,show -256*((historyExponent m+52+11)*A) =
      256*A + -256*((historyExponent m+64)*A) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [(F₀.pinned rₛ).large, Real.add_one_le_exp (256*A)]) (Real.exp_pos _).le
  filter_upwards [hg] with z hz he
  exact hz (fun hx => he (.inr hx))

theorem shapeStoppedError {f n : ℕ} {u χ : ℝ} {E : Set (ℕ → Ω)}
    (hk : k ≤ endIndex) (hA : 1 ≤ A)
    (ht : (ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ k))ᶜ ≤ Real.exp (-(restartPrice m K+2)*A))
    (h : d.FrozenSurvey k f n u χ (4*(frozenExponent q m.H K+64)) E) :
    d.FrozenSurvey k f n u χ (frozenExponent q m.H K+1) E ∧
    (ν₀).real (((fun k E => (h₀).safe (level (F₀.pinned rₛ) N θ k) \ E)) k E)ᶜ ≤ Real.exp (-256*(4*(frozenExponent q m.H K+64)*A)) := by
  have hp := (F₀.pinned rₛ).pos
  have he := slot_exponent m K
  constructor
  · refine ⟨h.activation,h.measurable,h.tail.trans (Real.exp_le_exp.mpr ?_),h.compact,h.cells⟩
    exact mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right (by linarith only [he]) hp.le) (by norm_num)
  have hk' : level (F₀.pinned rₛ) N θ k ≤ (F₀.pinned rₛ).grid.k := ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  dsimp only
  rw [Set.diff_eq,compl_inter,compl_compl]
  refine (measureReal_union_le _ _).trans ((add_le_add ht h.tail).trans ?_)
  rw [restartPrice]
  have e : -256*((4*(frozenExponent q m.H K+64)+11)*A) ≤
      -(1024*(frozenExponent q m.H K+64)+2)*A := by linarith only [hp]
  refine (add_le_add le_rfl (Real.exp_le_exp.mpr e)).trans ?_
  rw [←two_mul,show -256*(4*(frozenExponent q m.H K+64)*A) =
    2*A+ -(1024*(frozenExponent q m.H K+64)+2)*A by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hA,Real.add_one_le_exp (2*A)]) (Real.exp_pos _).le


end Board
end Gauge
end Critical.Shield.Method.Vary
end

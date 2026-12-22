import PaperAlignment.ShapeJumpLinks
import Critical.SpatialWindowGradient

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpGradientSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpGradientBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
variable {lo D : ℕ}
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
local notation "loss" => Real.exp (-H*A)

local notation "rslot" => level (F₀.pinned rₛ) N θ k
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "extent" => A^3 * rad k

local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)

theorem shapeMissedShift (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.GuardRadii hk i l D) (x t : UnitTorus) {p : Links N A θ k}
    (hp : p ∈ d.batch hk i) (hmiss : hits D x t p = 0) :
    ∀ᵐ z ∂ν₀, ∀ b ≤ l, ∀ y, dist y x ≤ (range₀) →
      (h₀).bareSpot (π₀) b ((shapeMotion d hk X).perturb.term t p z) y = 0 := by
  let V := (shapeMotion d hk X).perturb
  let B := (d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))
  let Y := (shapeMotion d hk X).measures
  obtain ⟨hp',hi⟩ := Finset.mem_filter.mp hp
  have he : A^D/lattice N A θ k p.1.1.1 ≤ dist x (place p.1 t) := by
    by_contra! h
    simp only [hits,if_pos h,one_ne_zero] at hmiss
  filter_upwards [(Y.realize W B).identity p.1 t] with z hz
  intro b hb y hy
  let c := (h₀).channels b (Fin.last b)
  have hm : p ∉ Lattice.hits (lattice N A θ k) (annulus N θ) y t (A^D/2) := by
    intro hu
    have hu' := (Finset.mem_filter.mp hu).2
    have h₁ := dist_triangle x y (place p.1 t)
    rw [dist_comm x y] at h₁
    have hr := (he.trans h₁).trans_lt (add_lt_add_of_le_of_lt (hy.trans (hg.span p.1.1.1 hi)) hu')
    rw [← add_div,add_halves] at hr
    exact (lt_irrefl _ hr)
  obtain ⟨hf,hu⟩ := Lattice.far (level:=fun a => level (F₀.pinned rₛ) N θ a)
    (d.grids hk) ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)) b c y t hg.grid (hg.width b hb) p hp' hm
  let g : c.signal →ₗ[ℝ] ℝ :=
    {toFun := fun u => u.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  let T := c.lift.comp ((π₀) b)
  have hh : g (T (V.h t p.2)) = 0 := hf
  have hv : g (T (V.primitive t p.1 z)) = 0 := by
    change g (T ((Y.realize W B).U p.1 t z)) = 0
    rw [hz]
    exact hu _
  change g (T (V.term t p z)) = 0
  simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]

theorem shapeMissedSpots (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.GuardRadii hk i l D) (x : UnitTorus) {p : Links N A θ k}
    (hp : p ∈ d.batch hk i) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus), hits D x t p = 0 →
      ∀ b ≤ l, ∀ y, dist y x ≤ (range₀) →
      (h₀).bareSpot (π₀) b ((shapeMotion d hk X).perturb.term t p z) y = 0 := by
  letI : MeasurableSpace (Directions ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)+1)) := borel _
  letI : BorelSpace (Directions ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)+1)) := ⟨rfl⟩
  let V := (shapeMotion d hk X).perturb
  let T (a : (ℕ → Ω) × UnitTorus) := V.term a.2 p a.1
  let U := {u : D₀ | ∀ b ≤ l, ∀ y, dist y x ≤ (range₀) →
    (h₀).bareSpot (π₀) b u y = 0}
  have hh : Measurable T :=
    (Even.Pieces.measured_term W (shapeMotion d hk X).measures
      ((d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))) p).measurable
  have hm : MeasurableSet {a : (ℕ → Ω) × UnitTorus |
      hits D x a.2 p = 0 → T a ∈ U} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun ((hits_meas D x p).comp measurable_snd)
      measurable_const).compl.union ((d.guard_closed x l ((range₀))).measurableSet.preimage hh)
  refine (Measure.ae_ae_comm (p:=fun z t => hits D x t p = 0 → T (z,t) ∈ U) hm).mpr ?_
  filter_upwards with t
  by_cases he : hits D x t p = 0
  · exact (d.shapeMissedShift hk X hg x t hp he).mono fun _ hz _ => hz
  · exact .of_forall fun _ h => (he h).elim


theorem shapeMissedRate (hk : k ≤ endIndex) (X : TangentV)
    (hl : l < (F₀.pinned rₛ).grid.k) (hp : RateProbes (F₀.pinned rₛ) K) (hL : l < level (F₀.pinned rₛ) N θ k)
    (hg : d.GuardRadii hk i l D) (x : UnitTorus) {p : Links N A θ k}
    (ht : p ∈ d.batch hk i) :
    ∀ᵐ z ∂μ₀, ∀ᵐ t ∂(volume : Measure UnitTorus), hits D x t p = 0 →
      d.sensorLine hl hp z x ((shapeMotion d hk X).perturb.term t p z) = 0 := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    have h' : (0:ℕ) < ⌊A⌋₊ := by exact_mod_cast (F₀.pinned rₛ).rolling_good.2.1.1
    exact_mod_cast Nat.succ_le_of_lt h'
  have he := ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  filter_upwards [ae_restrict_mem ((h₀).frozenSafe_meas he),
    ae_restrict_of_ae ((h₀).vector_support (π₀) hl hn),
    ae_restrict_of_ae (d.shapeMissedSpots hk X hg x ht)] with z hz hv hs
  have ht := (h₀).frozenSafe_good hz
  have hu : (h₀).frozenGood l z := ⟨ht.1,fun j hj => ht.2 j (hj.trans hL)⟩
  exact hs.mono fun t ht he => hv hu _ x (ht he)

variable {χ : ℝ}

theorem shapeScaledTicket (hk : k ≤ endIndex) (X : TangentV)
    (hl : l < (F₀.pinned rₛ).grid.k) (hp : RateProbes (F₀.pinned rₛ) K) (hL : l < level (F₀.pinned rₛ) N θ k)
    (hg : d.GuardRadii hk (pause (F₀.pinned rₛ) N θ k i) l D)
    (hh : d.UniformGradient k hp χ E) (x : UnitTorus) :
    ∀ᵐ z ∂μ₀, z ∉ E → ‖d.shapeRecent hk X i l z x‖ ≤
      ((scaling w A (r₀) X)*strip χ A) * ‖A^D*d.shapeHitSum hk X (pause (F₀.pinned rₛ) N θ k i) D x z‖ := by
  let S := d.batch hk (pause (F₀.pinned rₛ) N θ k i)
  have ht := (ae_ball_iff S.countable_toSet).mpr
    (fun p hat => d.shapeMissedRate hk X hl hp hL hg x hat)
  filter_upwards [hh,ht,ae_restrict_of_ae (d.shapeRecentExact hk X i hl hp),
    ae_restrict_of_ae (d.shapeHitsIntegrable hk X D x)] with z hz hu hr hi
  intro he
  have hs : 0 < scaling w A (r₀) X := Shot.factor_pos _ _ _ _
  rw [hr x,norm_mul,Real.norm_of_nonneg hs.le,norm_norm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  have hA : 1 ≤ A^D := one_le_pow₀ (by linarith only [(F₀.pinned rₛ).large])
  have hg := strip_nn χ A
  refine le_trans (b:=(strip χ A*A^D)*d.shapeHitSum hk X (pause (F₀.pinned rₛ) N θ k i) D x z) ?_ ?_
  · rw [shapeHitSum,← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi _).const_mul _) ?_
    filter_upwards [(ae_ball_iff S.countable_toSet).mpr hu] with t hs
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p h₁ => ?_)
    by_cases hb : dist x (place p.1 t) < A^D/lattice N A θ k p.1.1.1
    · rw [hits,if_pos hb,one_mul]
      exact ((d.sensorLine hl hp z x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hz he l hL hl x).trans
          (le_mul_of_one_le_right hg hA)) (norm_nonneg _))
    · have hm : hits D x t p = 0 := if_neg hb
      rw [hs p h₁ hm,hm,norm_zero,zero_mul,mul_zero]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) hg


end Board
end Gauge
end Critical.Shield.Method.Vary
end

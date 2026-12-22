import PaperAlignment.ShapeJumpHistory
import PaperAlignment.ShapeJumpChoices
import Critical.TransitTrialRestarts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpGreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpGreenSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpGreenBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

theorem shapeGreenResponse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N θ : ℝ} {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F.pinned rₛ) w N θ M) {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      d.Channels → d.NoiseAgrees k → ∀ {e : ℕ}, d.RowSource hk e →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A)) ∧
        ∀ {i D : ℕ}, d.WideGuard hk i D → 12+e ≤ D → ∀ X x, d.shapeShortResponse hk X i D x E
          (A^D) (Real.exp (-42*A)) := by
  obtain ⟨κ,C,hκ,_,h⟩ := shapePulseBound W m B
  filter_upwards [remote_price C (historyExponent m+16) hκ,
    cube_price M,Spatial.face_small (show (0:ℝ)<1/100 by norm_num),
    eventually_ge_atTop m.dependency] with A he hd hs hm
  intro N θ F rₛ w d k hk hg ha e hE
  obtain ⟨E,hb,hf,hE⟩ := hE
  refine ⟨E,hb,hf,?_⟩
  intro i D hi hD X x
  have ht := d.fit.pos hk
  let r := Tangent.Radii.radius N A θ k
  have hr : r ≤ Real.exp (-A/100) := (Real.log_le_iff_le_exp ht).mp (d.radius_upper hk)
  have hc : Spatial.Small r := hs.shrink ht (by
    rw [show -(1/100)*A = -A/100 by ring]; linarith only [hr,ht])
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  have hl := ((F.pinned rₛ).scheduled d.fit d.small hk).bound
  have hA := F.pos
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hu : ∀ z, ‖(d.room.self_of_nhds).jointRate (coord (F.grid.firstFace
      (-Critical.Budget.a*A)+1)) (level (F.pinned rₛ) N θ k) z‖ ≤ Real.exp ((historyExponent m+16)*A) :=
    fun z => ((d.room.self_of_nhds).jointRate_bound _ hl z).trans ((hg _ hl).trans hv)
  obtain ⟨hq,hT,hx⟩ := hd d.fit
  have hh := (mul_le_mul_of_nonneg_left hr (show 0 ≤ A^3 by positivity)).trans hx
  have hr' : A^3 * r / 14 ≤ 1 := by linarith only [hh]
  filter_upwards [d.shapeInactiveTerms hk X hi x hn hm ha,hE] with z hz hz'
  intro hz₀
  obtain ⟨hl',hs'⟩ := hz' hz₀
  refine ⟨?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    refine (d.entry_price hk z u x (by positivity : 0 ≤ A^e*‖u‖)
      (fun p _ => hs' u p)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hT
      (by positivity : 0 ≤ A^e)).trans ((pow_add A 12 e).ge.trans
        (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low) hD))) (norm_nonneg _)
  filter_upwards [hz hl'] with t hp
  intro b hb hmiss
  exact (d.muted_line hk x z _ (hp b hb hmiss) hr' hc.unit hκ.le (h d hk hc z) hq (hu z)).trans
    (mul_le_mul_of_nonneg_right (he hT) (norm_nonneg _))


end Board
end Gauge
end Critical.Shield.Method.Vary
end

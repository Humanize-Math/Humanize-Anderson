import PaperAlignment.ShapeJumpPure
import PaperAlignment.ShapeJumpSlices
import PaperAlignment.ShapeCrudeGood
import PaperAlignment.ShapeJumpUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpCrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000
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

local instance shapeJumpCrudeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpCrudeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}

open Cubic.Warm Critical.Shape.Sweep Tangent.Match.ShapeSolve

open Alarm.OffBall Alarm.Selection

theorem shape_crude_limit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (broad : Broad W φ ψ m B K) (J : ℝ) :
    ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/100000000 →
    ∀ᶠ M in atTop, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r : Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r) (-A,x,0) A τ M) {C : ℝ} (_h : Regime C A τ)
      (_hg : 0 < x.2.1) (_hq : x.2.1^2 * A ≤ 64),
      (-A,x,0) ∈ Plate β J A → Through ((F.pinned r).rolling A x) P (-A/100) (2*R) →
      d.SafeCost → d.Certified → ∀ j, ∀ _hj : j ≤ Tangent.Radii.count A A τ,
      ∀ X : TangentV, X ≠ 0 →
      (shapeSensor d.room d.fit d.small (upperValue d)).rows.D j X ≤ readingLimit A *
        ‖forward (Tangent.Radii.radius A A τ 0) x.2.1 X‖ := by
  filter_upwards [shape_jump_good W φ ψ m hb family hT hh hδ hu broad J,
    shape_energy_prefix W φ ψ m hb family K broad.width broad.localized broad.spatial hT hh hδ hu]
      with R hj he τ hτ _
  obtain ⟨n,γ,c,C,hγ,_,_,_,he⟩ := he J zero_lt_one
  obtain ⟨L,hL⟩ := exists_nat_gt (1/γ)
  have hl := (div_lt_iff₀ hγ).mp hL
  let δ := β*τ/8
  have hp : 0 < δ := div_pos (mul_pos q.beta hτ) (by norm_num)
  obtain ⟨κ,hκ,hj⟩ := hj (show 0 < δ/3 by positivity)
  have hr : Tendsto (fun N => Real.exp (Real.log N/100)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  refine Eventually.of_forall fun M => ?_
  filter_upwards [he,hj, Room.crude_ready m B ((n+1)*L+4),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1)))),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*sandwichPrice β)),
    hr.eventually (eventually_ge_atTop (2*max φ.radius ψ.radius)),
    history_packing κ hp, Tangent.Radii.crude_ready q.beta hu hτ,
    Tangent.Radii.crude_budget M hτ (show 0 < δ/3 by positivity),
    Method.meshes broad.localized q.setup, shapeEarlyTangent W φ ψ m hb,
    Move.full_moments W φ ψ m B hh, shapeRetention W φ ψ m B hh,
    eventually_ge_atTop (128:ℝ)]
      with A he hj hd hB hc hφ hpack hready hbudget hm hearly hfull hret ha
  intro F r x d C₀ _h hg hq hw hy hsc hcal j hj' X hX
  let a := F.pinned r
  let g := d.room.self_of_nhds
  let σ := Tangent.Radii.radius A A τ 0
  have hσ : 0 < σ := d.fit.pos (Nat.zero_le _)
  have hne : forward σ x.2.1 X ≠ 0 := by
    have hρ : ∀ X : TangentV, forward σ x.2.1 X = 0 ↔ X = 0 := by
      rintro ⟨u,b,t,U⟩
      simp [forward,div_eq_zero_iff,hσ.ne',hg.ne',Prod.ext_iff]
    exact mt (hρ _).mp hX
  have hK : RateProbes a K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (a.grid.pos _)) ?_ zero_lt_one y _)
      (hm a.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(a.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have h₁ : A/2 ≤ -((-A,x,(0:State)) : Input).1 := by dsimp;linarith only [ha]
  have h₂ : g.data.g ≤ 1 := by
    rw [Room.data,(values _ _ g.inside).2.1]
    change x.2.1 ≤ 1
    by_contra! h
    have h' : 1 < x.2.1^2 := by nlinarith only [h]
    linarith only [ha,hq,mul_le_mul_of_nonneg_right h'.le F.pos.le]
  have h₃ : ShapeGauges.Early (p:=128) g := by
    intro K₁ σ₁ T Y o l hl hp hu hv
    exact hearly (by decide : 0 < (128:ℕ)) (by norm_num;exact ha) g h₁ h₂ hl hp hu hv
  have h₄ := hfull d h₁ h₂ (X:=X)
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith only [ha])))
  refine d.fit.crude_triangle
    (D:=fun i => (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X)
    hready (norm_nonneg _) ?_ hj'
  intro i hi
  have hε := (d.exposure_radius hw hi (by linarith only [ha]) hφ).2.2.1
  obtain ⟨E,hE,hE',hlocal⟩ := hj d hw hg hy hi hε
  obtain ⟨hgrid,T,hT,hT',hs⟩ := he d hw hy hi
  refine d.shapeCrudeJoint hi hd (by linarith only [ha]) h₃ hK h₄.2 hc hE hT hE' hT' ?_
    (d.shapeCrudeHistory hi (hret d h₁ h₂) hsc hcal hg hne
      (by linarith only [ha]) rfl hbudget hκ hpack hE hlocal)
  exact fun z hz => short_chains hgrid hγ (grid_window a hB hl) (hs z hz).2.1.active.1

end Board
end Gauge
end Critical.Shield.Method.Vary
end

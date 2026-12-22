import PaperAlignment.ShapeJumpSafety
import PaperAlignment.ShapeJumpCost
import PaperAlignment.ShapeJumpHeat
import PaperAlignment.ShapeMovedEnergy
import Critical.SpatialRestartActive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpActiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpActiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

open Alarm.OffBall Alarm.Selection
theorem shape_active (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : shapeProbeWidth W q B m.H K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hc : SegmentClipping W φ ψ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000)
    (hclip : SegmentClipping W φ ψ (restartPrice m K + 2) (B/2))
    (hp : SegmentScreens W φ ψ m 2 B (restartPrice m K + 13)) :
    ∀ᶠ R in atTop, ∀ {J : ℝ}, 0 < J → ∀ {χ : ℝ}, 0 < χ → ∀ θ : ℝ, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r : Icc (0:ℝ) 1} {x : State} {M : ℝ}
      (b : Board (F.pinned r) (-A,x,0) A θ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r).rolling A x) P (-A/100) (2*R) → ∀ j, b.ActiveEnergies j χ := by
  have ha := shape_energy_prefix W φ ψ m hB family K hw hL hc hT hh hδ hβ
  have ht := Room.shape_heat W φ ψ m hB family (ζ₀:=plateDepth (frozenExponent q m.H K))
    hc hT hh hδ hβ
  have hs := shape_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hclip hp
  filter_upwards [ha,ht,(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hs]
    with R ha ht hs
  intro J _ χ hχ θ
  have hη : 0 < rowRate θ χ/4 := div_pos (rowRate_pos hχ θ) (by norm_num)
  obtain ⟨n,γ,c,C,hγ,hγ',_,_,he⟩ := ha J hη
  filter_upwards [he,ht (2*J) hη probeConstant_nonneg,hs (2*J),
    Method.meshes hL q.setup,Room.shape_prefix_costs (W:=W) (B:=B) φ ψ m K hγ hγ'
      (le_max_right 0 (historyExponent m+22)) n] with A he ht hs hm hd
  intro F r x M b hP hS j k _ _ hk
  let a := F.pinned r
  let g := b.room.self_of_nhds
  let p := a.scheduled b.fit b.small hk
  have hx : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hP.2.2
  have hl := b.radius_upper hk
  have hu := hs r.property g (neg_neg A) hx hS p hl
  obtain ⟨E,hE,hE',h₀'⟩ := ht r.property g p.bound p.arc (neg_neg A) hx hl hS
  obtain ⟨h₁,F',hF,hF',hv⟩ := he b hP hS hk
  have h₃ : (ν₀).real (E ∪ F' ∪ (g.safe (level a A θ k))ᶜ) ≤
      Real.exp (-256*((historyExponent m+63)*A)) := by
    let D := 256*(historyExponent m+63)
    have hD : D + 2 ≤ 5*(plateDepth (frozenExponent q m.H K)).val := depth_price m K
    have hA := a.pos
    have hh₁ := hE'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hD,Spatial.Deep.depth_pos (plateDepth (frozenExponent q m.H K))] :
        -(8*(plateDepth (frozenExponent q m.H K)).val) ≤ -(D+2)) hA.le))
    have hh₂ := hF'.trans (Real.exp_le_exp.mpr (show -256*((historyExponent m+64)*A) ≤ -(D+2)*A by
      unfold D;linarith only [hA]))
    have hh₃ := hu.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by unfold D; linarith only [restartPrice_lower m K] : -(restartPrice m K+2) ≤ -(D+2)) hA.le))
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hh₁ hh₂)) hh₃).trans ?_)
    have h₃ : 3 ≤ Real.exp (2*A) :=
      le_trans (by linarith only [a.large]) (Real.add_one_le_exp _)
    have hh' := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (-(D+2)*A)).le
    rw [←Real.exp_add,show 2*A+ -(D+2)*A = -256*((historyExponent m+63)*A)
      by unfold D;ring] at hh'
    linarith only [hh']
  refine ⟨fun z => g.frozenNoise_eq (coord _) (level a A θ k) z,_,(hE.union hF).union ((g.safe_meas h₁).compl),h₃,?_⟩
  have hK : RateProbes a K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (a.grid.pos _)) ?_ zero_lt_one y _)
      (hm a.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(a.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  filter_upwards [hd (v:=r) g (neg_neg A).ge h₁ hK (coord (a.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)] with z hz
  intro hi
  have hw : z ∈ g.frozenSafe (level a A θ k) := by
    rw [g.frozenSafe_eq h₁]
    exact of_not_not fun h => hi (.inr h)
  have hg := g.frozenSafe_good hw
  exact ⟨hg,(hz hg (hv z (fun h => hi (.inl (.inr h)))).2.1).2,
    h₀' z (fun h => hi (.inl (.inl h)))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

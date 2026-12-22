import PaperAlignment.PowerLensCrudeOrder
import PaperAlignment.EarlierFaceFloor
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensCrudePhysical : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

def ShortPointOrders (X : TangentV) (p : ℝ) (D : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ endIndex) {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
    BoundUpTo ν₀ (2*p) (d.rawDerivative hk X hj ht) D ∧
    ∀ x, BoundUpTo ν₀ (2*p) (d.shortRowEntry hσ hk X hj ht x) D

theorem T_crude_short_physical (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    {p : ℝ} (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A →
      0 < w.2.1.2.1 → w.2.1.2.1^2 * N ≤ 64 →
      ∀ {a b : ℝ}, |a| ≤ A → |b| ≤ A → ∀ x : TangentV,
        let X := Tangent.Match.trial a b w.2.1.2.1 x
        let H := trialInput w.2.1.2.1 ⌊A⌋₊ x
        d.ShortPointOrders hσ X p (Real.exp (c*A)*H) ∧
        d.AllCellOrders X p (Real.exp (c*A)*H) ∧ d.ShortTailOrders hσ X p H γ c := by
  obtain ⟨_,_,a,ha,hm⟩ := T_crude_real W φ m B family hp
  obtain ⟨b,hb,hb₀⟩ := T_crude_short_bound hσ W φ m B family (uσ.trans (by norm_num)) hp
  obtain ⟨γ,hγ,c,hc,ht⟩ := lens_tail_orders hσ uσ W φ m B family hp
  let e := max a (max b c)
  have he : 0 < e := ha.trans_le (le_max_left _ _)
  refine ⟨γ,hγ,e+6,by positivity,?_⟩
  intro M₀
  filter_upwards [hm M₀,hb₀,ht M₀,eventually_ge_atTop (4:ℝ)] with N hm hb₀ ht hN
  intro A θ M C J s w d hM g hw hg hq a₁ b₁ ha' hb' x X H
  have ha₀ : A/2 ≤ -w.1 := by linarith only [hw.1,d.fit.low,hN]
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    exact (g.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos g.ready.large (by norm_num))
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hX := d.trial_budget_floor hw g hg hq ha' hb' hn (Nat.floor_le s.pos.le) x
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  have hedge {D : ℝ} (hD : D ≤ e) (u : ℝ) :
      Real.exp (D*A-u)*(A^6*H) ≤ Real.exp ((e+6)*A-u)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hH
    have hu : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hu 6)
      (Real.exp_pos _).le) ?_
    rw [←Real.exp_nat_mul,←Real.exp_add]
    push_cast
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hD s.pos.le])
  have hedge' {D : ℝ} (hD : D ≤ e) : Real.exp (D*A)*(A^6*H) ≤ Real.exp ((e+6)*A)*H := by
    simpa only [sub_zero] using hedge hD 0
  have h₁ := hedge' (le_max_left a (max b c))
  have h₂ := hedge' ((le_max_left b c).trans (le_max_right _ _))
  obtain ⟨hraw,hcell,_⟩ := hm d hM g hw hv X hX.global
  refine ⟨?_,?_,?_⟩
  · intro k hk j hj t h
    exact ⟨lens_bound_mono (hraw hk hj h).1 h₁,fun z =>
      lens_bound_mono (hb₀ d ha₀ hv X hX.global hk hj h z) h₂⟩
  · intro i hi r y j
    exact lens_bound_mono (hcell hi y j) h₁
  intro k hk j hj t h hy hi z u hu
  obtain ⟨hsep,Y,hY,hl⟩ := ht d hM g hw hv X hX.global hk hj h hy hi z u hu
  have h₃ := hedge ((le_max_right b c).trans (le_max_right _ _)) (γ*u)
  exact ⟨fun h => lens_bound_mono (hsep h) h₃,Y,hY,lens_bound_mono hl h₃⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

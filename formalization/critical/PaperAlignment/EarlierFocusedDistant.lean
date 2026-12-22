import PaperAlignment.EarlierLinearLocality
import PaperAlignment.CrudeSeparation

/-! True row separation beyond a linear multiple of A, at every reading in an arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedDistantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
set_option Elab.async false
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

theorem jump_linear_distance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ D : ℝ, 16 ≤ D ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j < s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc j),
      ∀ (x : PT) (u : ℝ), D*A ≤ u → u*Real.exp t ≤ dist x.1 x.2 →
      ∀ i ≤ Tangent.Radii.count N A θ,
      Bound ((ν₀).restrict (d.room.self_of_nhds.safe j)) (2*p) (d.rowEntry hk X hj.le ht x)
        (Real.exp (-γ*u)*d.paperMajor X H i) := by
  obtain ⟨γ,hγ,hy⟩ := Room.earlier_linear_aperture q Ω
  obtain ⟨c,hc,he⟩ := high_moments W φ m B family.profiles hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hy.and (switch_ready W φ m B))
  refine ⟨γ/64,by positivity,?_⟩
  let D := max (max 16 (112/γ)) (64*(c+234)/γ)
  have hd : 16 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have he₁ : 112/γ ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have he₄ : 64*(c+234)/γ ≤ D := le_max_right _ _
  refine ⟨D,hd,?_⟩
  filter_upwards [he,eventually_ge_atTop T,eventually_ge_atTop (32769:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with N h hT' hN hlog
  intro A θ M s w d ha hv X H hf hs k hk j hj t ht x u hu hsep i hl
  have hA := hN.trans d.fit.low
  have hd' := (mul_le_mul_of_nonneg_right hd s.pos.le).trans hu
  have hdecay : Real.exp ((c+233)*A-γ/32*u)*H ≤ Real.exp (-(γ/64)*u)*d.paperMajor X H i := by
    have hm := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.floor_le_paperMajor hl X hm hlog)
      (Real.exp_pos _).le)
    rw [←mul_assoc,←Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hm
    linarith only [mul_le_mul_of_nonneg_left hu hγ.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp he₄) s.pos.le]
  have hH : 0 < H := pos_of_mul_pos_right
    (lt_of_lt_of_le (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X) hs) (Real.exp_pos _).le
  have hhi := h d ha hv X hf hs
  obtain ⟨h₁,h₂⟩ := hT A (hT'.trans d.fit.low)
  have hγu : 7*A ≤ γ*(u/8/2) := by
    linarith only [mul_le_mul_of_nonneg_left hu hγ.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp he₁) s.pos.le]
  have he := h₁ d.room.self_of_nhds hj.le ht (h₂ s) (u/8/2)
    (by linarith only [hd']) hγu (by linarith only [hsep,torus_pair_dist x])
  let D := 4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*(u/8/2))))*(4*(Real.exp (c*A)*H))
  have hcost : 2*D ≤ Real.exp ((c+233)*A-γ/32*u)*H := by
    have hh : D ≤ Real.exp ((c+232)*A-γ/4*(u/8))*H :=
      separation_exp (by linarith only [hA]) hH.le
    refine (mul_le_mul (show 2 ≤ Real.exp A by linarith only [hA,Real.add_one_le_exp A])
      hh (by unfold D;positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  have hx : 32769*(u/8/2/32769*Real.exp t) < dist x.1 x.2 := by
    linarith only [hsep,Real.exp_pos t,mul_le_mul_of_nonneg_right hd' (Real.exp_pos t).le,
      mul_le_mul_of_nonneg_right hA (Real.exp_pos t).le]
  have hR : Real.exp t ≤ u/8/2/32769*Real.exp t :=
    le_mul_of_one_le_left (Real.exp_pos _).le
      ((one_le_div (by norm_num : (0:ℝ) < 32769)).mpr (by linarith only [hA,hd']))
  have hfar := d.distant_row hk hj ht x hhi (by omega) he hR hx hH
  exact (hfar.bound (d.rowEntry_measured hk X hj.le ht x)).mono
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans (hcost.trans hdecay))

#print axioms jump_linear_distance
end Board
end Gauge
end Critical.Shield.Method.Vary
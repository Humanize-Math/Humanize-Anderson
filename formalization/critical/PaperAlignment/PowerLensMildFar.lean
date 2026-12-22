import PaperAlignment.PowerLensMildWindows
import PaperAlignment.PowerLensTrialBudget
import PaperAlignment.EarlierBriefLinear
import PaperAlignment.EarlierTrialMotion
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildDistantearlierFocusedDistantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_linear_distance (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
      Bound ((ν₀).restrict (d.room.self_of_nhds.safe j)) (2*p) (d.shortRowEntry hσ hk X hj.le ht x)
        (Real.exp (-γ*u)*d.paperMajor X H i) := by
  obtain ⟨γ,hγ,hy⟩ := Room.brief_linear_aperture hσ uσ q Ω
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
  have hfar := d.brief_distant_row hσ hk hj ht x hhi (by omega) he hR hx hH
  exact (hfar.bound ((d.shortRow_measured hσ hk X hj.le ht x).mono_measure Measure.restrict_le_self)).mono
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans (hcost.trans hdecay))

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance mildFarulJumpiEarlierTrialMotion8Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory

variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_jump_far_rows (uσ : σ ≤ 1/100) (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hc : RestartCover W φ m B K)
    (hK : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧
    ∃ E : ℝ, 16 ≤ E ∧ ∀ M : ℝ,
    ∀ᶠ N in atTop, ∀ {A θ C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
      TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X H →
      d.MildJumpFar hσ e X k H K₀ E δ γ := by
  obtain ⟨δ,hδ₁,D₁,hD₁,h₁⟩ := mild_linear_distance hσ uσ W φ m B family (by decide : 0 < 64)
  obtain ⟨γ,D₂,hγ,hD₂,h₂⟩ := brief_linear_locality hσ uσ W φ m B family (by decide : 0 < 64)
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [jump_safe family hh hb hδ hβ ht hc hK] with R hs
  filter_upwards [hs] with J hs
  refine ⟨δ,γ,hδ₁,hγ,?_⟩
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  intro M
  filter_upwards [hs,h₁,h₂ |M|,jump_short_global_moments hσ W φ m B hh (uσ.trans (by norm_num)),
    trial_jump_short_global_moments hσ W φ m B hh (uσ.trans (by norm_num)),eventually_ge_atTop (64:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hs h₁ h₂ hg₀ hg hN hlog
  intro A θ C x s d hr hx hrun k hk y hl hu e X H hX l hl₁ hl₂ p V u hu₀
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hA : 1 ≤ A := by linarith only [hN.trans d.fit.low]
  have hH := hX.nn
  have hmajor := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  by_cases hzero : forward (Tangent.Radii.radius N A θ 0) x.2.1 X = 0
  · have hb := hg₀ d hw hv X (H:=0) (by
      change ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ 0
      rw [hzero,norm_zero]) hl₂ e p
    rw [mul_zero] at hb
    have hb' : Bound ν₀ 128 V 0 := hb.limit (by decide)
    constructor
    · intro _
      exact hb'.mono (by positivity)
    intro U _
    exact (Twin.jump_cond_cost (rawInfo W (testing U p.1)).le hb').mono (by rw [mul_zero]; positivity)
  have hX' := hX.global
  have hscale : scaling (-A,x,0) A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H :=
    (balancing_norm (w:=(-A,x,0)) s.pos.le hzero).trans hX'
  have hj := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hy := Real.exp_le_exp.mp
    ((d.origin_radius_lower hlog).trans ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl))
  have hr' (i : ℕ) (hi : i < l) : Tangent.Radii.radius N A θ i ≤ Real.exp y :=
    (d.fit.site_le hr (by omega : i ≤ k) hk.le).trans hl
  have h₃ := (mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) s.pos.le).trans hu₀
  have h₄ := (mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) s.pos.le).trans hu₀
  have h₅ := hs d hx hrun e
  have h₆ := hg d hw hv X hX hl₂ e p
  have h₇ := d.room.self_of_nhds.safe_meas e.bound
  constructor
  · intro hsep
    refine (Twin.jump_transfer (a:=0) (rawInfo W (testing 0 p.1)).le hA hH h₇ h₅ h₆).1 ?_
    exact h₁ d hw hv X hX' hscale hl₂ hj e.arc p u h₃ hsep k hk.le
  intro U hU
  refine (Twin.jump_transfer (r:=0) (rawInfo W (testing U p.1)).le hA hH h₇ h₅ h₆).2 ?_
  obtain ⟨Y,hY,hY'⟩ := h₂ d le_rfl hr hplate hv X hX' hscale hl₂ hj e.arc hy hr' p u h₄ k hk.le
  exact ⟨_,hY.mono (rawInfo_mono (Metric.closedBall_subset_closedBall hU)) le_rfl,hY' _ (by decide)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end


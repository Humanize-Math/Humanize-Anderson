import Critical.AnnulusFrozenHigh
import Critical.AnnulusEvenEnvelope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

theorem frozen_trial_moment (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) {n : ℕ} (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
        ∀ (x : TangentV) {j : ℕ}, j ≤ Tangent.Radii.count N A θ →
          let z := h.geometry d.fit hg hq
          let p := z.budget h.ready
          let X := Tangent.Match.trial a b p.g x
          let H := d.request p z.size x X j
          d.FrozenHigh X (2*n) H c := by
  obtain ⟨c,hc,he⟩ := frozen_high_moments W φ m B hp hn
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with N hf
  intro A θ M C s w d hl h hg hq a b ha hb x j hj z p X H
  have hw : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (matched_bounds h hg hq ha hb d.fit.low).2.2
  have hi := d.trial_request h hg hq ha hb x hj
  exact hf d hl hw X hi (fun hv => (balancing_norm s.pos.le hv).trans hi)

theorem frozen_higher_coarse (hk : k ≤ endIndex) (hl : l ≤ s.grid.k)
    (hh : d.FrozenHigh X 256 H c) {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀) :
    FrozenCoarse (P:=P) i l μ (d.frozenState hk X) (σ₀) (E₀) := by
  intro j hj
  have hj' := (Finset.mem_Icc.mp hj).2.trans hl
  obtain ⟨Y,hY,hy⟩ := (hh.2.1 j hj').add (hh.2.2 hk j hj') (by decide)
  refine ⟨Y,hY.limit (by decide),?_⟩
  filter_upwards [ae_mono hμ hy] with z hz
  rw [←Real.norm_of_nonneg (show 0 ≤ (σ₀) from (Shot.factor_pos A (r₀) w.2.1.2.1 X).le),
    ←_root_.norm_smul (σ₀) (d.frozenState hk X z j),frozenState,smul_add]
  exact hz

theorem frozen_sensor_bound (hk : k ≤ endIndex) (hl : l < s.grid.k)
    (hp : RateProbes s K) (z : ℕ → Ω) (x : UnitTorus) :
    d.frozenSensor hk X l z x ≤ sensorCost q K *
      (‖(forward (r₀) w.2.1.2.1 X)‖*s.reserve+(σ₀)*‖d.frozenState hk X z l‖) := by
  let v := (v₀)
  let c := (σ₀)
  let D := d.frozenState hk X z l
  let η := ‖v‖*s.reserve+‖D‖
  have hn := s.reserve_pos
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : c*‖v‖ = ‖forward (r₀) w.2.1.2.1 X‖ := by
    unfold v passing
    rw [_root_.norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      ←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have hK : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have he := (h₀).frozen_kinetic_sensor hl z (v:=v) (D:=D) (η:=η) hp
    ((mul_le_mul_of_nonneg_right hK hn.le).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (by positivity)) x
  have hu := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sensorCost_nn _ _) (s.grid.unit _ hl)) (by unfold η; positivity))
  refine (mul_le_mul_of_nonneg_left hu hc.le).trans_eq ?_
  unfold η
  rw [mul_left_comm,mul_add c,←mul_assoc c,hv]

theorem frozen_sensor_envelope (hk : k ≤ endIndex) {l : ℕ} (hl : l < s.grid.k)
    (hp : RateProbes s K) {c : ℝ} {p : ℕ} (hn : p ≠ 0) (hh : d.FrozenHigh X p H c)
    (hm : sensorCost q K ≤ Real.exp A) (ha : s.Account (Real.exp (2*A))) :
    ∃ Y : (ℕ → Ω) → ℝ, Even.Bound ν₀ p Y (Real.exp ((c+10)*A)*H) ∧
      (∀ z, 0 ≤ Y z) ∧ ∀ᵐ z ∂ν₀,
        ∀ x : UnitTorus, d.frozenSensor hk X l z x ≤ Y z := by
  let v := forward (r₀) w.2.1.2.1 X
  have hc : 0 ≤ Real.exp (c*A)*H := (norm_nonneg v).trans hh.1
  have he := (hh.2.1 l hl.le).add (hh.2.2 hk l hl.le) hn
  obtain ⟨Y,hY,hy⟩ := he
  let b := ‖v‖*s.reserve
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) s.reserve_pos.le
  let f z := sensorCost q K * (b + ‖Y z‖)
  have hc' := sensorCost_nn q K
  refine ⟨f,?_,fun z => mul_nonneg hc' (add_nonneg hb (norm_nonneg _)),?_⟩
  · have hs : s.reserve ≤ Real.exp (8*A) := by
      refine ha.reserve.trans_eq ?_
      rw [←Real.exp_nat_mul]
      push_cast
      ring_nf
    have hu := ((Even.Bound.constant (Real.norm_of_nonneg hb).le).add hY.norm hn).scale
      (sensorCost q K)
    rw [Real.norm_of_nonneg hc'] at hu
    refine hu.mono ?_
    have h₁ := mul_le_mul hh.1 hs s.reserve_pos.le hc
    have hd := s.pos
    have h₂ : Real.exp (8*A)+2 ≤ Real.exp (9*A) := by
      rw [show 9*A=8*A+A by ring,Real.exp_add]
      have h₃ : 3 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
      nlinarith only [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 8*A),h₃]
    refine (mul_le_mul hm (add_le_add h₁ le_rfl) (by exact add_nonneg hb (add_nonneg hc hc))
      (Real.exp_pos _).le).trans ?_
    refine le_trans (b:=Real.exp A*(Real.exp (9*A)*(Real.exp (c*A)*H))) ?_ (le_of_eq ?_)
    · refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right h₂ hc)) (Real.exp_pos _).le
      ring
    rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    ring_nf
  · filter_upwards [hy] with z hY
    intro x
    have hu := d.frozen_sensor_bound (X:=X) hk hl hp z x
    refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc')
    rw [←Real.norm_of_nonneg (show 0 ≤ (σ₀) from (Shot.factor_pos A (r₀) w.2.1.2.1 X).le),
      ←_root_.norm_smul (σ₀) (d.frozenState hk X z l),frozenState,smul_add]
    exact hY.trans (le_abs_self _)

end Board
end Gauge
end Critical.Shield.Method.Vary

import Critical.AnnulusEvenHigh
import Critical.AnnulusEvenOutput
import Critical.AnnulusEvenSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredCeilingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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
variable {k : ℕ}

private theorem current_scalar {t c A β Q : ℝ} (ha : 3 ≤ A) (ht : Real.exp (-A/44) ≤ t)
    (hb : 4/β^2 ≤ Real.exp (2*A)^2) (hq : Q ≤ Real.exp (11*A)) :
    4/β^2/t*(Q*Real.exp (c*A)+(Real.exp (c*A)+Real.exp (c*A))) ≤
      Real.exp ((c+17)*A) := by
  have hp := (Real.exp_pos _).trans_le ht
  have hd : 4/β^2 / t ≤ Real.exp (5*A) := by
    refine (div_le_div₀ (sq_nonneg _) hb (Real.exp_pos _) ht).trans ?_
    rw [←Real.exp_nat_mul,←Real.exp_sub,Real.exp_le_exp]
    push_cast
    linarith only [ha]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le) le_rfl) (by positivity : 0 ≤ 4/β^2/t)).trans ?_
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  have hl : 3 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hw : 1 ≤ Real.exp (11*A) := Real.one_le_exp_iff.mpr (by linarith only [ha])
  have he := le_mul_of_one_le_left (Real.exp_pos (c*A)).le hw
  refine (mul_le_mul_of_nonneg_left (show Real.exp (11*A)*Real.exp (c*A)+
    (Real.exp (c*A)+Real.exp (c*A)) ≤ 3*(Real.exp (11*A)*Real.exp (c*A)) by
      linarith only [he]) (Real.exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ Real.exp (11*A)*Real.exp (c*A))) (Real.exp_pos _).le).trans_eq ?_
  simp only [←Real.exp_add]
  ring_nf

theorem finite_current (hk : k ≤ endIndex) (X : TangentV) {c : ℝ}
    (hl : Real.exp (-A/88) ≤ rad k)
    (ha : s.Account (Real.exp (2*A))) (hp : d.Higher X 128 1 c) :
    Even.Capped ν₀ 128 (d.current hk hk X) (Real.exp ((c+17)*A)) := by
  let p := s.scheduled d.fit d.small hk
  obtain ⟨hv,ht,hu⟩ := hp
  simp only [mul_one] at hv ht hu
  have hh := d.current_128 hk hk X (ht _ p.bound) (hu hk _ p.bound)
  refine hh.mono ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hv (kineticCost_nn s)) le_rfl)
    (div_nonneg (by positivity) (d.site hk).positive.le)).trans ?_)
  apply current_scalar (by linarith only [s.large])
  · rw [site_time]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le hl 2)
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  · refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (one_div_nonneg.mpr (half_pos q.beta).le)
      ha.gap 2)
    field_simp [q.beta.ne']
    ring
  · refine (le_add_of_nonneg_right (Real.exp_pos (10*A)).le).trans ?_
    simpa only [show (10:ℝ)+1=11 by norm_num] using bill_price ha (le_refl 10)

theorem early_ceiling (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ), Real.exp (-A/88) ≤
        Tangent.Radii.radius N A θ k → ∀ X : TangentV, X.1 = 1 →
        ‖direction (reverseVelocity (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
        Even.Capped ν₀ 128 (d.current hk hk X) (Real.exp (c*A)) := by
  obtain ⟨c,hc,he⟩ := high_moments W φ m B hp (by decide : 0 < (64:ℕ))
  obtain ⟨N₀,hne⟩ := eventually_atTop.mp (Gauge.account W φ m B)
  refine ⟨c+17,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop N₀] with N hf hN A θ M s w d hl hw k hk ht X hx hv
  have h₁ : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*1 := by
    rw [forward_reverse _ _ _ hx,norm_neg,mul_one]
    exact hv.trans (Real.exp_le_exp.mpr (by linarith only [s.pos]))
  exact d.finite_current hk X ht (hne A (hN.trans d.fit.low) s)
    (hf d hl hw X h₁ ((actual_price s.pos.le hx).trans h₁))

end Board
end Gauge
end Critical.Shield.Method.Vary

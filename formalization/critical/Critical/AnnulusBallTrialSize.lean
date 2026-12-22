import Critical.AnnulusBallSeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallTrialSizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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
variable {E : Set (ℕ → Ω)} {v : ℕ} {u γ : ℝ}
local notation "touching" => fun x => Room.touch (h₀) l x \ E

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem origin_lower (hw : w ∈ Plate β J A) : 1 ≤ A*w.2.1.2.1 := by
  have ha := s.pos
  have he : 1 ≤ w.2.1.2.1*Real.sqrt (-w.1) :=
    (show 1 ≤ Real.pi by linarith only [Real.two_le_pi]).trans hw.2.2.strength.1
  have hg := (Real.exp_pos _).trans_le ((h₀).annular_coupling (by linarith only [s.large]))
  have h₁ : Real.sqrt (-w.1) ≤ A :=
    Real.sqrt_le_iff.mpr ⟨ha.le,by nlinarith only [s.large,(h₀).hi]⟩
  exact he.trans ((mul_le_mul_of_nonneg_left h₁ hg.le).trans_eq (mul_comm _ _))

theorem trial_size (hw : w ∈ Plate β J A) (hj : j < endIndex) (hl : l ∈ between s N θ j)
    (ht : t₀ ≤ A^o*s.grid.t 0) (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) (x : TangentV) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    let X := Tangent.Match.trial a b p.g x
    scaling w A (r₀) X * shortSize s (passing w A (r₀) X) ≤
      A^((o+1)*5+4) * d.request p z.size x X j := by
  intro z p X
  have ht' := d.origin_lower hw
  have hA := s.pos
  have h₁ : 2 ≤ A := by linarith only [s.large]
  have h₂ : 1 ≤ A := by linarith only [h₁]
  let T := A^(o+1)
  have he : A ≤ T := le_self_pow₀ h₂ (Nat.succ_ne_zero _)
  have hn := h.ready.large
  have hz : (T^2)⁻¹ ≤ z.size := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : T⁻¹ ≤ w.2.1.2.1 := (inv_anti₀ hA he).trans (by
      rwa [← one_div,div_le_iff₀' hA])
    rw [←inv_pow,sq]
    exact mul_le_mul h₄ ((inv_anti₀ (zero_lt_one.trans_le hn) (d.fit.low.trans he)).trans h₃)
      (by unfold T; positivity) hg.le
  have hp : (T^3)⁻¹ ≤ p.W j := by
    refine le_trans (inv_anti₀ (by positivity : 0 < A^o) ?_) (d.origin_ratio hj hl ht)
    exact (pow_le_pow_right₀ h₂ (Nat.le_succ _)).trans
      (le_self_pow₀ (h₂.trans he) (by decide : (3:ℕ) ≠ 0))
  have hu := d.request_norm p x X (h₂.trans he) hz hp
  have hgu : w.2.1.2.1 ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have hb' : |b| ≤ A := by
    have h₃ : N^θ ≤ N := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by linarith only [h.short] : θ ≤ 1)
    have h₄ : 2+C ≤ N := by linarith only [h.constant,h.low,h₃]
    exact hb.trans ((mul_le_mul h₄ (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hg.le hgu))
      (sq_nonneg _) (zero_le_one.trans hn)).trans ((mul_one _).le.trans d.fit.low))
  have he' : ‖X‖ ≤ A^2*‖x‖ := matched_trial h₁ (ha.trans d.fit.low) hb'
    ((abs_of_pos hg).le.trans (hgu.trans h₂)) x
  refine (d.scaled_size ht' X).trans ((mul_le_mul_of_nonneg_left
    (he'.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg A))) (sq_nonneg A)).trans_eq ?_)
  rw [pow_add,pow_mul]
  unfold T
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary


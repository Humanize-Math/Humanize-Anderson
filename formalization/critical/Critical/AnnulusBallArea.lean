import Critical.AnnulusBallVersion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallAreaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem price_ratio {x t A : ℝ} (ht : 0 < t) (hx : 0 < x)
    (ha : 256 ≤ A) (he : x ≤ A^o*t) :
    x/t^3 * (8*(24*(A^2*Real.sqrt x)))^4 ≤ A^(12+o*3) := by
  have ha' : 0 < A := by linarith only [ha]
  rw [pow_add,pow_mul A o]
  refine le_trans (b:=((192:ℝ)^4*A^8)*(x/t)^3) (le_of_eq ?_) ?_
  · rw [mul_pow,mul_pow,mul_pow,show Real.sqrt x^4 = x^2 by
          rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hx.le]]
    ring
  exact mul_le_mul ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 192) (by linarith only [ha] : (192:ℝ) ≤ A) 4)
    (by positivity : 0 ≤ A^8)).trans_eq (by ring))
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ht).mpr he) 3)
    (by positivity) (by positivity)

def passage (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k) (l : ℕ)
    (z : ℕ → Ω) (x : UnitTorus) :=
  scaling w A (r₀) X * area s l i (d.faceVersion hk X hi z) x

theorem passage_meas (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k) (l : ℕ) :
    Measurable (Function.uncurry (d.passage hk X hi l)) :=
  measurable_const.mul (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (window_measured (Shot.warm_pos (s.grid.pos (i+1))) (d.face_measured hk X hi)
      (24*(A^2*Real.sqrt (s.grid.t (l+1)))))))

theorem passage_nonneg (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k)
    (l : ℕ) (z : ℕ → Ω) (x : UnitTorus) : 0 ≤ d.passage hk X hi l z x :=
  mul_nonneg (Shot.factor_pos _ _ _ _).le
    (mul_nonneg (s.grid.pos _).le (Real.sqrt_nonneg _))

theorem passage_bounded (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k)
    (l : ℕ) (z : ℕ → Ω) : ∃ D : ℝ, ∀ x, d.passage hk X hi l z x ≤ D := by
  have hh : Continuous (d.passage hk X hi l z) :=
    continuous_const.mul (continuous_const.mul
      (Real.continuous_sqrt.comp (window_cont (Shot.warm_pos (s.grid.pos (i+1)))
        (d.faceVersion hk X hi z) (24*(A^2*Real.sqrt (s.grid.t (l+1)))))))
  obtain ⟨D,hD⟩ := isCompact_univ.bddAbove_image hh.continuousOn
  exact ⟨D,fun x => hD ⟨x,mem_univ _,rfl⟩⟩

theorem passage_moment (hk : k ≤ endIndex) (hi : i < level s N θ k)
    (hR : t₀ ≤ A^o*s.grid.t (i+1)) (x : UnitTorus)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {p : ℕ} (hp : p ≠ 0)
    (hc : ∀ u, Even.Bound μ (2*p) (d.oldEntry hk X hi u) H) :
    Even.Bound μ (2*p) (fun z => d.passage hk X hi l z x) (A^(12+o*3)*H) := by
  have ht := s.grid.pos (i+1)
  have hr := s.grid.pos (l+1)
  have hn := s.pos
  have hσ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hH := (hc (0,0)).pos
  let R := 24*(A^2*Real.sqrt (s.grid.t (l+1)))
  have hb : 0 < R := by unfold R; positivity
  have hw := (window_rms hp (Shot.warm_pos ht) (d.face_measured hk X hi) x hb hH
    (show 0 ≤ (σ₀)*(s.grid.t (i+1))^3 by positivity) hc).scale ((t₀)/(s.grid.t (i+1))^3)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (t₀)/(s.grid.t (i+1))^3),←mul_assoc] at hw
  have he (y : ℝ) : ((t₀)/(s.grid.t (i+1))^3) • ((σ₀)*(s.grid.t (i+1))^3*y) =
      (σ₀)*((t₀)*y) := by
    rw [smul_eq_mul]
    field_simp
    ring
  simp only [he] at hw
  exact hw.mono (mul_le_mul_of_nonneg_right (price_ratio ht hr s.large hR) hH)

end Board
end Gauge
end Critical.Shield.Method.Vary


import PaperAlignment.FixedPrice
import PaperAlignment.FixedLaw

/-! No centering variable is varied inside the fixed measurement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

def atCentered (x₀ : State) (w : Input) (z : ℕ → Ω) :=
  p.atMatrix x₀ 0 w z - ∫ u, p.atMatrix x₀ 0 w u ∂ν₀

include h hx₀ in
theorem fixed_screen_centered_meas : Measurable (p.atCentered x₀ w) :=
  (p.atMatrix_meas h hx₀ 0).sub measurable_const

include h b hx₀ in
theorem fixed_screen_range (ha : N ≤ A) (hk : lowProbe k) (z : ℕ → Ω) :
    |p.atMatrix x₀ k w z| ≤ X^5 := by
  have hh := ref_bound b ha hk hx₀.1
  have hs : (refSum t₀ (kinetic x₀) k)^2 ≤ X^4 := by
    refine le_trans (sq_abs (refSum t₀ (kinetic x₀) k)).ge
      ((pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (by ring))
  have hl : 2*(t₀/β) ≤ 2 := by linarith only [time_small b]
  have ht := Mass.pos (-N/100)
  have hβ := q.beta
  refine (p.atMatrix_bound h hx₀ k z).trans ((add_le_add
    (mul_le_mul hs hl (by positivity) (by positivity)) hh).trans ?_)
  rw [pow_succ X 4]
  linarith only [mul_le_mul_of_nonneg_right b.account.large (by positivity : 0 ≤ X^4),
    pow_le_pow_right₀ b.account.one (by decide : 2 ≤ 4),sq_nonneg X]

include h b hx₀ in
theorem fixed_screen_centered_bound (ha : N ≤ A) (z : ℕ → Ω) :
    |p.atCentered x₀ w z| ≤ X^8 := by
  have hb (u) := p.fixed_screen_range h b hx₀ ha (k:=0) (Or.inl rfl) u
  have hh : |∫ z, p.atMatrix x₀ 0 w z ∂ν₀| ≤ X^5 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun u => ?_) : ∀ᵐ u ∂ν₀, ‖p.atMatrix x₀ 0 w u‖ ≤ X^5)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact hb u
  have hx := b.account.pos
  refine (abs_sub ..).trans ((add_le_add (hb z) hh).trans (le_trans ?_
    (pow_le_pow_right₀ b.account.one (by decide : 6 ≤ 8))))
  rw [pow_succ X 5]
  linarith only [mul_le_mul_of_nonneg_right b.big (by positivity : 0 ≤ X^5),
    one_le_pow₀ b.account.one (n:=5)]

end Shot
end Gauge
end Critical.Shield.Method.Vary

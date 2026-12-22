import Critical.MeterAccount

/-! Initial clipping and moving noise, with a deterministic reserve for
the kinetic variation at all later steps. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

variable {X : ℝ} (p : s.Account X) (h : s.Room w) (g : s.Room u)

def charge (X : ℝ) (h : s.Room w) (g : s.Room u) (z : ℕ → Ω) :=
  X^5 * dist w u + 8 * ‖h.noise z - g.noise z‖

include p

theorem covers_dist (z : ℕ → Ω) : dist w u ≤ charge X h g z := by
  refine (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ p.one (n := 5))).trans ?_
  exact le_add_of_nonneg_right (by positivity)

theorem covers_matrix (z : ℕ → Ω) : dist w u*s.reserve ≤ charge X h g z := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (p.reserve.trans
    (pow_le_pow_right₀ p.one (by decide : 4 ≤ 5))) dist_nonneg).trans
      (le_add_of_nonneg_right (by positivity))

theorem covers_field (z : ℕ → Ω) :
    ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤ charge X h g z := by
  have hb := (s.start 0).hb
  have hn := s.pos
  have ha : 0 < Real.pi / Real.sqrt (A+2) := by positivity
  have hx := p.pos
  let Y := ‖φ.sample (Seed.copy W 0) h.data.i.ε z - φ.sample (Seed.copy W 0) g.data.i.ε z‖
  have hp : 0 ≤ Y := norm_nonneg _
  have hm := VaryMatrix.initial_motion W φ h.data.kinetic g.data.kinetic h.data.c g.data.c
    hb.le ha (i := h.data.i) (j := g.data.i) h.coupling_min g.coupling_min z hp
    (fun x => by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((φ.sample (Seed.copy W 0) h.data.i.ε z -
          φ.sample (Seed.copy W 0) g.data.i.ε z).norm_coe_le_norm x))
  have ht : B/h.data.i.ε^2/(Real.pi/Real.sqrt (A+2)) ≤ X^4 := by
    rw [div_eq_mul_inv (B/h.data.i.ε^2)]
    exact (mul_le_mul (h.maximum.trans p.ceiling) p.bottom (by positivity)
      (by positivity)).trans_eq (by ring)
  have h₁ := mul_le_mul ht (h.coupling_dist g) (abs_nonneg _) (by positivity)
  have h₂ := add_le_add
    ((h.threshold_dist g).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left p.ceiling (by norm_num : (0:ℝ) ≤ 2)) dist_nonneg))
    (mul_le_mul_of_nonneg_right g.coupling_max hp)
  refine (hm.trans (add_le_add (add_le_add h₁ h₂) (h.mass_dist g))).trans ?_
  have h₃ : X^4 + 2*X^3 + 1 ≤ X^5 := by
    rw [pow_succ X 4]
    linarith only [mul_le_mul_of_nonneg_left p.large (by positivity : 0 ≤ X^4),
      one_le_pow₀ p.one (n := 4),pow_le_pow_right₀ p.one (by decide : 3 ≤ 4)]
  change X^4*dist w u + (2*X^3*dist w u+8*Y) + dist w u ≤ X^5*dist w u+8*Y
  linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ dist w u from dist_nonneg)]

end Gauge
end Critical.Shield.Method.Vary

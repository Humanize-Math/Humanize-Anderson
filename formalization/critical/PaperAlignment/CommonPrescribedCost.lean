import PaperAlignment.CommonPrescribedStart
import PaperAlignment.CommonPrescribedPosition

/-! A common charge for any two bare matrices on one strip.
Only the zero-coordinate noise enters the charge. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Input" => ℝ × State × State
open Method
namespace Position
variable {w u : Input} {X : ℝ} (p : a.Account X) (h : Position a w) (g : Position a u)

def charge (X : ℝ) (h : Position a w) (g : Position a u) (z : ℕ → Ω) :=
  X^5 * dist w u + 8 * ‖h.noise z - g.noise z‖

include p
theorem covers_matrix (z : ℕ → Ω) : dist w u*a.reserve ≤ charge X h g z := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (p.reserve.trans
    (pow_le_pow_right₀ p.one (by decide : 4 ≤ 5))) dist_nonneg).trans
      (le_add_of_nonneg_right (by positivity))

theorem covers_field (z : Space Ω) :
    ‖h.allowed.base.V z - g.allowed.base.V z‖ ≤ charge X h g z.1 := by
  have hb := (a.start 0).hb
  have hn := a.pos
  have ha : 0 < Real.pi / Real.sqrt (n+2) := by positivity
  have hx := p.pos
  let Y := ‖φ.sample (Seed.copy W 0) h.data.i.ε z.1 - φ.sample (Seed.copy W 0) g.data.i.ε z.1‖
  have hp : 0 ≤ Y := norm_nonneg _
  have hm := initial_motion W φ h.data.kinetic g.data.kinetic h.data.c g.data.c
    hb.le ha (i := h.data.i) (j := g.data.i) h.coupling_min g.coupling_min z hp
    (fun x => by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((φ.sample (Seed.copy W 0) h.data.i.ε z.1 -
          φ.sample (Seed.copy W 0) g.data.i.ε z.1).norm_coe_le_norm x))
  have ht : B/h.data.i.ε^2/(Real.pi/Real.sqrt (n+2)) ≤ X^4 := by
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

theorem covers_history (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (z : Space Ω) :
    ‖((h.allowed.strip hₐ).pre j).V z - ((g.allowed.strip hₐ).pre j).V z‖ ≤
      Real.exp (Gauge.historyExponent m*n) * charge X h g z.1 := by
  refine Allowed.history_exp hₐ h.allowed g.allowed z hj ?_ (covers_field p h g z)
  have he := a.reserve_pos.le
  exact (mul_le_mul_of_nonneg_right kinetic_dist he).trans (covers_matrix p h g z.1)

#print axioms covers_history
end Position
end Critical.Shield.Prescribed

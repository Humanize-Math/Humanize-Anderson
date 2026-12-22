import Critical.TangentThirdInterval


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextCarryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {D g H R L : ℝ} {a : RealAxis.HeatSymbol} {W : ℝ → Channels Ω} {V : Channels Ω}
open Set

def covarianceCost (D R : ℝ) := 256*Stay.traceMass*(1+R) + 64*D^2

def total (μ : Measure Ω) (r : ℝ) (V : Channels Ω) (g H M : ℝ) :=
  charge (radiusTime r) (third μ V) + bill g H M

theorem bill_pos (hg : 0 ≤ g) (hh : 0 ≤ H) (hm : 0 ≤ M) : 0 ≤ bill g H M := by
  unfold bill
  positivity

theorem free_total (μ : Measure Ω) (r : ℝ) (V : Channels Ω)
    (hm : 0 ≤ M) (p : Price (radiusTime r) C (third μ V)) :
    g^3*H ≤ total μ r V g H M := by
  unfold total bill
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hm)).trans
    (le_add_of_nonneg_left p.sharp.nonnegative)

theorem PieceAt.connected_price {U : Channels Ω} (h : PieceAt μ D g H M t U)
    (hm : 0 ≤ M) (hr : r ≤ t) (hR : 0 ≤ R)
    (p : Price (radiusTime r) C (third μ V))
    (p' : Price (radiusTime t) (R*g^3*H) (third μ U - third μ V))
    (a : RealAxis.HeatSymbol) :
    ‖connected μ a t U‖ ≤ covarianceCost D R * total μ r V g H M := by
  have ht := h.rows 0 0
  have hg := ht.coupling
  have hh := ht.tangent
  have hb := bill_pos hg hh hm
  have hn := p.sharp.nonnegative
  have hx := ((p.sharp.free (time_order hr)).weaken
    (mul_le_of_le_one_left hn ((div_le_one (pos t)).mpr (time_order hr)))).add p'
  rw [add_sub_cancel] at hx
  have hl := h.lower hm
  refine (h.balanced.diagonal (by positivity) hx hl a).trans ?_
  have h₀ : charge (radiusTime r) (third μ V)+R*g^3*H ≤
      (1+R)*total μ r V g H M := by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (le_add_of_nonneg_right hb)
      (mul_le_mul_of_nonneg_left (free_total μ r V hm p) hR)
  have hy : bill g H M ≤ total μ r V g H M := le_add_of_nonneg_left hn
  have hp := Stay.traceMass_nonneg
  rw [show 16*(4*D^2*bill g H M) = 64*D^2*bill g H M by ring]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 256*Stay.traceMass))
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 64*D^2))).trans_eq
      (by unfold covarianceCost;ring)

theorem Smooth.jump_forward (h : Smooth μ a W D g H M s t)
    (u : ℝ) (hu : u ∈ Icc s t)
    (p' : Price (radiusTime s) (L*g^3*H) (third μ (W s) - third μ V))
    (hl : L + (u-s)*loopCost D ≤ R) :
    Price (radiusTime u) (R*g^3*H) (third μ (W u) - third μ V) := by
  have ht := (h.points u hu).rows 0 0
  have hx := ((p'.free (time_order hu.1)).weaken
    (mul_le_of_le_one_left p'.nonnegative ((div_le_one (pos u)).mpr
      (time_order hu.1)))).add (h.increment u hu)
  rw [add_comm (third μ (W s) - third μ V),sub_add_sub_cancel] at hx
  exact hx.weaken (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (pow_nonneg ht.coupling _)) ht.tangent))

theorem Smooth.variance_drift (h : Smooth μ a W D g H M s t)
    (hm : 0 ≤ M) (hr : r ≤ s) (hR : 0 ≤ R)
    (p : Price (radiusTime r) C (third μ V))
    (p' : Price (radiusTime s) (L*g^3*H) (third μ (W s) - third μ V))
    (hl : L + (t-s)*loopCost D ≤ R) :
    ‖variance μ (W t) - variance μ (W s)‖ ≤
      covarianceCost D R * total μ r V g H M * (t-s) := by
  refine differential (f:=fun u => variance μ (W u)) (v:=fun u => connected μ a u (W u))
    h.valid h.variance_eq ?_
  intro u hu
  have h₀ := h.points u hu
  have hd := loopCost_nonneg (h₀.rows 0 0).constant
  have he := (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub_right hu.2 s) hd)).trans hl
  exact h₀.connected_price hm (hr.trans hu.1) hR p (h.jump_forward u hu p' he) a

end Critical.Tangent.Cubic

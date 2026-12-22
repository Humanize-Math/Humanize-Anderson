import PaperAlignment.GapReadings

/-! A single exponential modulus for decisions, for all radii. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Cascade.Plan
variable {β F C b L W : ℝ} {s : Setup β}
  (p : Plan s W L F C b 0)

def start := max p.A (p.A/p.q)

def rate := min (b*p.θ) (p.c*p.q)

def scalar (P : ℝ) :=
  max (Real.exp (p.rate*p.start)) (P*(C+F*cost s 1 p.η))

theorem start_pos : 0 < p.start :=
  (zero_lt_one.trans_le p.large).trans_le (le_max_left _ _)

theorem rate_pos (hb : 0 < b) : 0 < p.rate :=
  lt_min (mul_pos hb p.ht) (mul_pos p.hc p.hq)

theorem scalar_pos (P : ℝ) : 0 < p.scalar P :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

theorem inner {U : ℝ} (hb : 0 < b) (hU : U ≤ p.start) (P : ℝ) :
    1 ≤ p.scalar P * weight p.rate U := by
  calc
    1 = Real.exp (p.rate*p.start) * weight p.rate p.start := by
      rw [weight,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
    _ ≤ _ := mul_le_mul (le_max_left _ _) (weight_anti (p.rate_pos hb) hU)
      (weight_pos _ _).le (p.scalar_pos P).le

theorem outer {P U : ℝ} (hC : 0 < C) (hF : 0 < F) (hP : 0 < P) (hU : 0 ≤ U) :
    P*(C*weight (b*p.θ) U + F*(cost s 1 p.η*weight (p.c*p.q) U)) ≤
      p.scalar P * weight p.rate U := by
  have hh {ρ : ℝ} (hρ : p.rate ≤ ρ) : weight ρ U ≤ weight p.rate U :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρ) hU)
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos p.rate U).le)
  rw [mul_assoc P (C+_), add_mul, mul_assoc F]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hh (min_le_left _ _)) hC.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh (min_le_right _ _))
      (cost_pos s zero_lt_one p.he).le) hF.le)) hP.le

end Cascade.Plan

open Cascade
namespace Method
variable {β N τ n K δ C b L : ℝ} {s : Setup β}
  {i : Cutoff} {m : Method s} {r : Mesh s N τ} {B c : ℝ}
  {d : Kinetic} {a : RealAxis.HeatSymbol} {hn : 0 < n} {j : ℕ}

variable {u v : Tape j} {x : UnitTorus} {E : ℝ}

theorem Decisions.enlarge {D : ℝ} (h : m.Decisions i r B c d a hn j u v x E)
    (he : E ≤ D) : m.Decisions i r B c d a hn j u v x D :=
  ⟨h.1.trans he,h.2.trans he⟩

theorem Trials.modulus (h : m.Trials i r B c d a hn j δ K C b)
    (hd : 0 < δ) (hC : 0 < C) (hb : 0 < b) (hL : 0 < L) (hs : Switch L) (hj : j < r.k)
    (p : Plan s m.width.B (m.switchCost L) (fee K δ) C b 0)
    {U : ℝ} (hx : matchOn j u v x (U*Real.sqrt (r.t (j+1)))) :
    m.Decisions i r B c d a hn j u v x (p.scalar (m.switchFee L) * Cascade.weight p.rate U) := by
  rcases le_total U p.start with hU|hU
  · exact decisions_unit.enlarge (p.inner hb hU _)
  have hu : 0 < U := p.start_pos.trans_le hU
  have hq : p.A ≤ p.q * U := by
    rw [mul_comm p.q U]
    exact (div_le_iff₀ p.hq).mp ((le_max_right _ _).trans hU)
  have he : jitter r j n j u x = jitter r j n j v x := by
    have hh := hx (channel j j) x (show dist x x ≤ U*Real.sqrt (r.t (j+1)) by
      rw [dist_self]; positivity)
    simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hh]
  have hl := h.readings hd hC hL hs hj p hu ((le_max_left _ _).trans hU) hq hx
  have hh := decisions_of_readings hL hs (add_nonneg
    (mul_nonneg hC.le (Cascade.weight_pos _ _).le)
    (mul_nonneg (fee_pos _ _).le (mul_nonneg
      (Cascade.cost_pos s zero_lt_one p.he).le (Cascade.weight_pos _ _).le))) he hl
  exact hh.enlarge (p.outer hC (fee_pos _ _) (m.switchFee_pos hL) hu.le)

end Method
end Critical.Shield

import Critical.TangentFlowWarmPay
import Critical.TangentThirdWarmRoutes


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)

/-! Bounds on spatial integrals of the actual cumulants imply the
seven-frequency coefficients. All external heat factors are kept. -/

variable {U : Tap → Slot Ω} {s D g H : ℝ}

structure Costs (μ : Measure Ω) (U : Tap → Slot Ω) (s D g H : ℝ) : Prop where
  first  : size (fun a => avg μ (U a).value) ≤ ENNReal.ofReal (D*g/s)
  first' : size (fun a => avg μ (U a).tangent) ≤ ENNReal.ofReal (D*H/s)
  second : size₂ (fun a b => pair μ (U a).value (U b).value) ≤ ENNReal.ofReal (D*g^2)
  second' : size₂ (fun a b => d2 μ (U a) (U b)) ≤ ENNReal.ofReal (D*g*H)
  third  : size₃ (fun a b c => triple μ (U a).value (U b).value (U c).value) ≤
    ENNReal.ofReal (D*g^3*s)
  third' : size₃ (fun a b c => d3 μ (U a) (U b) (U c)) ≤ ENNReal.ofReal (D*g^2*H*s)
  fourth' : size₄ (fun a b c d => d4 μ (U a) (U b) (U c) (U d)) ≤
    ENNReal.ofReal (D*g^3*H*s^2)

def bands (U : Tap → Slot Ω) : Channels Ω := fun i j => U (tap i j)

theorem read_bound {v : ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ‖v‖ₑ ≤ ENNReal.ofReal b) : ‖v‖ ≤ b := by
  rwa [← ofReal_norm_eq_enorm,ENNReal.ofReal_le_ofReal_iff hb] at h

theorem Costs.pieces [IsFiniteMeasure μ] (h : Costs μ U s D g H) (hu : Line μ U)
    (hs : 0 < s) (hd : 0 ≤ D) (hg : 0 ≤ g) (hh : 0 ≤ H) (k l : I) :
    Pieces μ (tile (bands U) k l) s D g H (spread s k l) := by
  have he {v} (h : tile (bands U) k l v) : ∃ r : Fr, v = U (tone r) := by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(0,0),rfl⟩
    · exact ⟨(0,k),rfl⟩
    · exact ⟨(k,0),rfl⟩
    · exact ⟨(0,l),rfl⟩
    · exact ⟨(l,0),rfl⟩
    · exact ⟨(l,k),rfl⟩
    exact ⟨(k,l),rfl⟩
  have hr : 1 ≤ spread s k l := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg hs.le (squareSum_nonneg _)))
    (le_add_of_nonneg_right (mul_nonneg hs.le (squareSum_nonneg _)))
  refine ⟨hs,hd,hg,hh,zero_le_one.trans hr,?_,?_,?_,?_,?_,?_,?_⟩
  · intro _ hx
    obtain ⟨r,rfl⟩ := he hx
    rw [mul_comm]
    exact (le_div_iff₀ hs).mp (read_bound (by positivity)
      (((hu.top.represent le_top).pay r.1 r.2).trans h.first))
  · intro _ hx
    obtain ⟨r,rfl⟩ := he hx
    rw [mul_comm]
    exact ((le_div_iff₀ hs).mp (read_bound (by positivity)
      (((hu.one.represent le_rfl).pay r.1 r.2).trans h.first'))).trans
        (le_mul_of_one_le_right (by positivity) hr)
  · intro _ _ hx hy
    obtain ⟨r,rfl⟩ := he hx
    obtain ⟨p,rfl⟩ := he hy
    exact read_bound (by positivity) ((hu.ordinary₂ hu r p).trans h.second)
  · intro _ _ hx hy
    obtain ⟨r,rfl⟩ := he hx
    obtain ⟨p,rfl⟩ := he hy
    exact (read_bound (by positivity) ((hu.couple hu r p).trans h.second')).trans
      (le_mul_of_one_le_right (by positivity) hr)
  · intro _ _ _ hx hy hz
    obtain ⟨r,rfl⟩ := he hx
    obtain ⟨p,rfl⟩ := he hy
    obtain ⟨q,rfl⟩ := he hz
    exact read_bound (by positivity) ((hu.ordinary₃ hu hu r p q).trans h.third)
  · intro _ _ _ hx hy hz
    obtain ⟨r,rfl⟩ := he hx
    obtain ⟨p,rfl⟩ := he hy
    obtain ⟨q,rfl⟩ := he hz
    exact (read_bound (by positivity) ((hu.triplet hu hu r p q).trans h.third')).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hr) hs.le)
  intro _ _ _ _ hx hy hz hw
  obtain ⟨r,rfl⟩ := he hx
  obtain ⟨p,rfl⟩ := he hy
  obtain ⟨q,rfl⟩ := he hz
  obtain ⟨t,rfl⟩ := he hw
  exact (read_bound (by positivity) ((hu.quartet hu hu hu r p q t).trans h.fourth')).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hr) (sq_nonneg _))

end Warm

end Critical.Tangent.Cubic

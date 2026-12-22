import Critical.TransitArcLoopWheel

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance loopAllPiecesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)


variable {U : Tap → Slot Ω} {s D g H : ℝ} {V : Channels Ω}

def anySlot (V : Channels Ω) (X : Slot Ω) := ∃ i j, X = V i j

theorem Costs.any_pieces [IsFiniteMeasure μ] (h : Costs μ U s D g H) (hu : Line μ U)
    (hv : bands U = slots s V)
    (hs : 0 < s) (hd : 0 ≤ D) (hg : 0 ≤ g) (hh : 0 ≤ H) :
    Pieces μ (anySlot (slots s V)) s D g H 1 := by
  have he {v} (h : anySlot (slots s V) v) : ∃ r : Fr, v = U (tone r) := by
    obtain ⟨i,j,hij⟩ := h
    rw [← hv] at hij
    exact ⟨(i,j),hij⟩
  have hr : (1:ℝ) ≤ 1 := le_rfl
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


def shade (s : ℝ) (i : I) := (leg s i)^2

theorem shade_pos (s : ℝ) (i : I) : 0 < shade s i := sq_pos_of_pos (leg_pos _ _)

theorem shade_le {s : ℝ} (hs : 0 ≤ s) (i : I) : shade s i ≤ 1 := by
  have hf : 0 ≤ frequency i := squareSum_nonneg _
  exact pow_le_one₀ (leg_pos _ _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) hf))

theorem shade_weight (hs : 0 ≤ s) (k : I) : s ≤ shade s k * weight s k := by
  rw [shade,show weight s k = warmWeight s k from rfl,refund]
  exact le_mul_of_one_le_right hs
    (le_add_of_nonneg_right (mul_nonneg hs (squareSum_nonneg _)))

def veil (s : ℝ) (k l j : I) := shade s k * shade s l * shade s j

theorem veil_pos (s : ℝ) (k l j : I) : 0 < veil s k l j :=
  mul_pos (mul_pos (shade_pos _ _) (shade_pos _ _)) (shade_pos _ _)

end Warm
end Critical.Tangent.Cubic

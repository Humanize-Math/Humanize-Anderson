import Critical.FastGrowthTable

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastGrowthClosingOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}

def cap (A K : ℝ) := (1+2*K)*Real.exp (rise A K*K)
def loss (A K : ℝ) := 2*rest A K*cap A K

namespace Account
variable [IsProbabilityMeasure μ] (h : Account S μ a L W N K R A ε E F G)
  (f : S.Intervals μ a L W N (posted S μ a L W N A E) F G)
include h f

theorem uniform (hi : i ≤ S.n) :
    excess S μ a L W N i ≤ cap A K/N := by
  have hn := h.mesh.positive
  have hk := zero_lt_one.trans_le h.bounds.large
  have hp := rise_nonneg h.near hk.le
  have hd : (rise A K*(1/N))*(S.time S.n-S.time 0) ≤ rise A K*K := by
    refine (mul_le_mul_of_nonneg_left h.bounds.duration (by positivity :
      0 ≤ rise A K*(1/N))).trans_eq ?_
    field_simp
    ring
  have hh : excess S μ a L W N 0 + ∑ j ∈ Finset.range S.n, balance E F G j ≤
      (1+2*K)/N := by
    have hu := mul_le_of_le_one_right (div_nonneg hk.le hn.le) h.small
    unfold excess
    rw [add_div,mul_div_assoc]
    linarith only [h.paid,hu,h.bounds.initial,div_nonneg hk.le hn.le]
  refine (gronwall h.valid.order (by positivity) (fun j => ?_)
    (h.charged f) (h.change f) hd hh hi).trans_eq ?_
  · unfold excess
    positivity
  unfold cap
  ring

theorem total (hr : loss A K*R ≤ ε) :
    S.total μ a L W N (posted S μ a L W N A E) F G ≤ K/N*ε := by
  have hn := h.mesh.positive
  have hk := zero_lt_one.trans_le h.bounds.large
  have hp := rest_nonneg h.near hk.le
  have hR := (one_div_pos.mpr hn).le.trans h.mesh.small
  have hc : 0 ≤ cap A K := by unfold cap; positivity
  let c := rest A K*(1/N)*(cap A K/N)*R
  have hh (i : ℕ) (hi : i < S.n) := local_bill (E := E i) (U := F i) (V := G i)
    h.near (h.clip hi) (h.uniform f hi.le)
  unfold Table.total
  refine (travel (g := c) (by unfold c; positivity) hh h.bounds.duration h.paid).trans ?_
  have he : c*(K*N) = K/N*(loss A K*R)/2 := by
    unfold c loss
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hr (div_nonneg hk.le hn.le)]

end Account
end Growth
end Critical.LinearFlow.Meter.Trace

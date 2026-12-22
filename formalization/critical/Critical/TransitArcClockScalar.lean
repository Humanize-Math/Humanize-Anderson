import Critical.TransitArcClockTable
import Critical.TransitArcClockPrice

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcClockScalarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 300000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}


variable {U V c : ℝ} {D : ℕ → ℝ}
  [IsProbabilityMeasure μ]


variable {β M : ℝ}

theorem clock_bounds (hv : S.Valid a) (hm : Geometry S a L N R)
    (htest : ∀ i < S.n, Remainder μ (S.d i) (S.t i) (S.t (i+1))
      (S.time i) (S.time (i+1)) a L (S.P i) (W/N) (E i))
    (hf : S.Intervals μ a L W N D F G) (hwire : wireCost none*R ≤ 8*target none)
    (hc : wireCost none*R ≤ (β/8)/(2*Real.pi^2))
    (hp : ∑ i ∈ Finset.range S.n, balance E F G i ≤ K/N*ε/2)
    (hk : K*ε ≤ β/1000)
    (hd : S.time S.n-S.time 0 ≤ (1-3*β/4)*M)
    (hb : 0 < β) (hu : β ≤ 1) (hl : N ≤ M) (hM : M ≤ 2*N)
    (hg : 2 ≤ N*g^2) (hg' : M*g^2 ≤ 2*Real.pi^2*(1+β/16))
    (hε : |N*g^2-N*(S.data μ a L W N).b 0| ≤ β/1000) :
    1 ≤ N*(S.data μ a L W N).b S.n ∧ N*(S.data μ a L W N).b S.n ≤ 256/β := by
  have hn := hm.positive
  have h₀ := hn.trans_le hl
  have ha : 1 ≤ 2*Real.pi^2 := by nlinarith only [Real.two_le_pi]
  have ha' : 2*Real.pi^2 ≤ 32 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
  have hf' : N*(∑ i ∈ Finset.range S.n, balance E F G i) ≤ β/1000 := by
    refine (mul_le_mul_of_nonneg_left hp hn.le).trans ?_
    rw [← mul_div_assoc,← mul_assoc,mul_div_cancel₀ _ hn.ne']
    linarith only [hk,hb]
  obtain ⟨hlow,hstart,hbig⟩ := clock_opening hn h₀ hM hb hu ha hg hg' hε hf'
  have hc' : 8*target none + wireCost none*R ≤ (1+β/8)/(2*Real.pi^2) := by
    rw [add_div,show 8*target none = 1/(2*Real.pi^2) by
      rw [target,continuum]; ring]
    exact add_le_add_left hc _
  obtain ⟨h₁,h₂⟩ := reciprocal_table hv hm htest hf hwire hc' (by positivity)
    hstart hbig (by positivity) (clock_reciprocal hb h₀ (zero_lt_one.trans_le ha) ha' hd)
  refine ⟨hlow.trans (mul_le_mul_of_nonneg_left h₁ hn.le),?_⟩
  apply (mul_le_mul_of_nonneg_left h₂ hn.le).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hb h₀) hb]
  linarith only [mul_le_mul_of_nonneg_right hl hb.le]

end Growth
end Critical.LinearFlow.Meter.Trace

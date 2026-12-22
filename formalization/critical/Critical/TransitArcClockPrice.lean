import Critical.FastClampTable

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcClockPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 210000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {W N σ ε : ℝ} {S : Table Ω} {E F G : ℕ → ℝ} {i : ℕ}


variable {M β d₀ p ℓ : ℝ}

theorem clock_reciprocal (hb : 0 < β) (hm : 0 < M) (ha : 0 < A) (ha' : A ≤ 32)
    (ht : ℓ ≤ (1-3*β/4)*M) :
    1/(256/(β*M)) ≤ 1/(A*(1+β/8)/M) - (1+β/8)/A*ℓ := by
  have hp : 0 < 1+β/8 := by positivity
  have hu : M*(1-β/8) ≤ M/(1+β/8) := by
    rw [le_div_iff₀ hp,mul_assoc]
    exact mul_le_of_le_one_right hm.le (by nlinarith only [sq_nonneg β])
  have hf : (1+β/8)*ℓ ≤ (1-5*β/8)*M := by
    refine (mul_le_mul_of_nonneg_left ht hp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg β]) hm.le
  rw [one_div_div,one_div_div, mul_comm A, ← div_div M (1+β/8) A,div_mul_eq_mul_div,
    ← sub_div,le_div_iff₀ ha]
  linarith only [hu,hf,mul_le_mul_of_nonneg_left ha' (mul_pos hb hm).le,mul_pos hb hm]

theorem clock_opening (hn : 0 < N) (hm : 0 < M) (hM : M ≤ 2*N)
    (hb : 0 < β) (hu : β ≤ 1) (ha : 1 ≤ A)
    (hg : 2 ≤ N*g^2) (hg' : M*g^2 ≤ A*(1+β/16))
    (hε : |N*g^2-N*b| ≤ β/1000) (hp : N*p ≤ β/1000) :
    1 ≤ N*(b-p) ∧ p < b ∧ b+p ≤ A*(1+β/8)/M := by
  have hw : 1 ≤ N*(b-p) := by linarith only [hg,(abs_le.mp hε).2,hp,hu]
  refine ⟨hw,sub_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hw) hn.le),?_⟩
  have he : b+p-g^2 ≤ (β/500)/N := by
    rw [le_div_iff₀ hn]
    linarith only [(abs_le.mp hε).1,hp]
  have hr := mul_le_mul_of_nonneg_left he hm.le
  have hi : M*((β/500)/N) ≤ 2*(β/500) := by
    rw [← mul_div_assoc,div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right hM hb.le]
  rw [le_div_iff₀ hm]
  linarith only [hg',hr,hi,hb,mul_le_mul_of_nonneg_right ha hb.le]

end Growth
end Critical.LinearFlow.Meter.Trace

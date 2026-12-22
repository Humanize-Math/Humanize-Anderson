import Critical.ClockCharacterScan

/-! The expense of the two normalizations by the running variance. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




open Quadrature Return.Difference

variable {U E : Z → UnitTorusOperator} {G : KineticMatrix} {N H : ℝ}


variable {p q f g : ℝ}

theorem powers (hN : 1 ≤ N) :
    4*N^2*chargeFee N + 2*N*chargeFee N ≤ Shield.Method.modeFee N/2 ∧
    16*N^2*chargeFee N + 4*N^2*chargeFee N ≤ Shield.Method.modeFee N/2 := by
  have hp := zero_lt_one.trans_le hN
  have ht : 2*N*chargeFee N ≤ 2*N^2*chargeFee N := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hN (by decide)) zero_le_two)
      (chargeFee_nonneg hp)
  have he : N^2*chargeFee N = Shield.Method.modeFee N/1000000 := by
    unfold chargeFee Shield.Method.modeFee
    field_simp
    ring
  have hu : 0 ≤ Shield.Method.modeFee N := by unfold Shield.Method.modeFee; positivity
  constructor <;> linarith only [he,ht,hu]

theorem reciprocal (hN : 1 ≤ N) (hp : (1/2)/N ≤ p) (hq : (1/2)/N ≤ q)
    (h : |p-q| ≤ chargeFee N) :
    0 < 1/p ∧ 0 < 1/q ∧ 1/p ≤ 2*N ∧ 1/q ≤ 2*N ∧ |1/p-1/q| ≤ 4*N^2*chargeFee N := by
  have hn := zero_lt_one.trans_le hN
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hp' : 1/p ≤ 2*N := (div_le_iff₀ hp₀).mpr (by linarith only [(div_le_iff₀ hn).mp hp])
  have hq' : 1/q ≤ 2*N := (div_le_iff₀ hq₀).mpr (by linarith only [(div_le_iff₀ hn).mp hq])
  refine ⟨by positivity,by positivity,hp',hq',?_⟩
  rw [show 1/p-1/q = 1/p*(1/q)*(q-p) by field_simp,
    abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/p),abs_of_pos (by positivity : 0 < 1/q),
    abs_sub_comm q,show 4*N^2 = 2*N*(2*N) by ring]
  exact mul_le_mul (mul_le_mul hp' hq' (by positivity) (by positivity)) h (abs_nonneg _) (by positivity)

theorem normalized (hN : 1 ≤ N) (hp : (1/2)/N ≤ p) (hq : (1/2)/N ≤ q)
    (h : |p-q| ≤ chargeFee N) (hf : |f| ≤ 1) (hg : |f-g| ≤ chargeFee N) :
    |f/p-g/q| ≤ Shield.Method.modeFee N/2 := by
  obtain ⟨_,h₂,_,hq',hd⟩ := reciprocal hN hp hq h
  have hn := zero_lt_one.trans_le hN
  rw [show f/p-g/q = f*(1/p-1/q) + 1/q*(f-g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos h₂]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hf).trans hd)
    (mul_le_mul hq' hg (abs_nonneg _) (by positivity))).trans (powers hN).1

theorem normalized_sq (hN : 1 ≤ N) (hp : (1/2)/N ≤ p) (hq : (1/2)/N ≤ q)
    (h : |p-q| ≤ chargeFee N) (hf : |f| ≤ 1/N) (hg : |f-g| ≤ chargeFee N) :
    |f/p^2-g/q^2| ≤ Shield.Method.modeFee N/2 := by
  obtain ⟨h₁,h₂,hp',hq',hd⟩ := reciprocal hN hp hq h
  have hn := zero_lt_one.trans_le hN
  rw [show f/p^2-g/q^2 = f*(1/p+1/q)*(1/p-1/q) + (1/q)^2*(f-g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (add_pos h₁ h₂),abs_of_nonneg (sq_nonneg (1/q))]
  have he : |f| *(1/p+1/q) ≤ 4 := by
    refine (mul_le_mul hf (add_le_add hp' hq') (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring
  have hh : (1/q)^2 ≤ 4*N^2 := (pow_le_pow_left₀ h₂.le hq' 2).trans_eq (by ring)
  refine (add_le_add (mul_le_mul he hd (abs_nonneg _) (by norm_num))
    (mul_le_mul hh hg (abs_nonneg _) (by positivity))).trans ?_
  linarith only [(powers hN).2]

end Critical.TwoLoop.Physical.Character

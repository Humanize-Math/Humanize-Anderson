import Critical.ClockWickTransport

/-! One edge of the Fourier generator, controlled uniformly and on the ten kinetic directions. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]



namespace Pin


theorem edge_bound (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hs : Stationary μ (r.field j t) t) (k : Grid 4) :
    |edgeRate r j t k| ≤
      2*(Mean.baseline μ (r.field j t) t + Mean.price μ (r.field j t) t) := by
  let V := r.field j t
  let e := physicalMeanEndpointOrder
  let τ := radiusTime t
  have ht := Mass.pos t
  have hw : Mass.multiplier v.p.a t k * Real.exp (Projection.rate k * τ) ≤ 2*τ := by
    rw [Mass.multiplier,freeHeatSymbol,mul_assoc,← Real.exp_add]
    refine mul_le_of_le_one_right (mul_nonneg zero_le_two ht.le) (Real.exp_le_one_iff.mpr ?_)
    have hh : 1+squareSum (periodicFrequency 1 k) ≤ 2*v.p.a.ω k := v.p.a.lower k
    unfold τ Projection.rate
    linarith only [mul_le_mul_of_nonneg_left hh ht.le,ht,
      mul_nonneg ht.le (squareSum_nonneg (periodicFrequency 1 k))]
  have hl := Mean.PairPath.input_limited hi 1
  have hb : τ * (∫ z, ‖Mean.first μ V t z‖) ≤
      Mean.baseline μ V t + Mean.price μ V t := by
    have hm : (∫ z, Mean.first μ V t z) = physicalArityFullMass μ (peeling t) V 1 :=
      Mean.PairPath.pinned_mass hi hs e
    refine (mul_le_mul_of_nonneg_left (Mean.profile_norm t (Mean.first_cont μ t hl))
      ht.le).trans_eq ?_
    rw [hm,mul_add,Mean.baseline]
    change _ = _ + scaledCumulantNorm 2 (Real.exp t)
      (removeCumulantDiagonal (radiusTime t/16) (Mean.first μ V t))
    simp only [V,τ,scaledCumulantNorm,zpow_ofNat,radiusTime]
  have hu : M r j k t = (average μ V (k,k)).re := (mode_real hi.symm k).symm
  rw [edgeRate,hu,abs_mul,abs_of_pos (Mass.multiplier_pos _ _ _),measured hl hs k]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_integral_le_integral_norm _)) (Mass.multiplier_pos _ _ _).le).trans ?_
  simp only [norm_mul,diagonal_read,read_norm]
  rw [integral_const_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hw (integral_nonneg fun _ => norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

omit [IsProbabilityMeasure μ] in
theorem edge_dir {H : ℝ} {Q : KineticMatrix}
    (hQ : matrixCube Q (1/8)) (ha : v.p.a = matrixHeat Q hQ)
    (hm : |radiusTime t*M r j 0 t| ≤ H) (i l : Fin 4)
    (hd : |M r j 0 t - M r j (direction i l) t| ≤ H) :
    |edgeRate r j t (direction i l) - edgeRate r j t 0| ≤ radiusTime t*(600*H) := by
  let k := direction i l
  let τ := radiusTime t
  have ht : 0 < τ := Mass.pos _
  have hH := (abs_nonneg _).trans hm
  let s := matrixForm Q (periodicFrequency 1 k)
  have hs : 0 ≤ s := form_nonneg hQ _
  have hu : s ≤ 256 := by
    unfold s k
    linarith only [(hQ.elliptic (periodicFrequency 1 (direction i l))).2,direction_bound i l]
  have hv : freeHeatSymbol τ (v.p.a.ω k) = Real.exp (-τ) * Real.exp (-τ*s) := by
    rw [ha,freeHeatSymbol,← Real.exp_add]
    congr 1
    change -τ*(1+s) = _
    ring
  have hz : v.p.a.ω 0 = 1 := by rw [ha];exact symbol_zero
  have hx : Real.exp (-τ*s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ht,hs])
  have hy : |Real.exp (-τ*s)-1| ≤ τ*256 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    linarith only [Real.add_one_le_exp (-τ*s),mul_le_mul_of_nonneg_left hu ht.le]
  have hr : τ*|M r j 0 t| ≤ H := by
    rw [abs_mul,abs_of_pos (Mass.pos t)] at hm
    exact hm
  have h₁ : |Real.exp (-τ*s)*(M r j k t-M r j 0 t)| ≤ H := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hd
  have h₂ : |(Real.exp (-τ*s)-1)*M r j 0 t| ≤ 256*H := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans
      (by linarith only [hr])
  have he : edgeRate r j t k - edgeRate r j t 0 =
      2*τ*Real.exp (-τ) * (Real.exp (-τ*s)*(M r j k t-M r j 0 t) +
      (Real.exp (-τ*s)-1)*M r j 0 t) := by
    simp only [edgeRate,Mass.multiplier,hz]
    rw [hv,freeHeatSymbol]
    change 2*τ*(Real.exp (-τ) * Real.exp (-τ*s))*M r j k t - 2*τ*Real.exp (-τ*1)*M r j 0 t = _
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*τ*Real.exp (-τ))]
  have hc := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hh : 2*τ*Real.exp (-τ) ≤ 2*τ :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith only [ht]))
  exact (mul_le_mul hh hc (abs_nonneg _) (by positivity)).trans
    (by change 2*τ*(H+256*H) ≤ τ*(600*H);linarith only [mul_nonneg ht.le hH])

end Pin
end Character
end Critical.TwoLoop.Physical

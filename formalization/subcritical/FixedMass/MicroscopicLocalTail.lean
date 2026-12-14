import FixedMass.InitialTruncation
import PAM4D.TaggedFourierProfiles

/-! The cell chaining bound on a physical ball, with a cell count depending
on the ball radius divided by the microscopic cutoff. -/

open Filter MeasureTheory PAM4D Set
open scoped BigOperators ENNReal
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 900000 in
theorem microscopicNoise_local_sup_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε R B K b : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K)
    (hClear : ε * (2 * (R + 3)) < 1) (hb : 0 ≤ b) (x : UnitTorus)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (ξ : UnitTorus → Ω → ℝ) (hCont : ∀ ω, Continuous (fun z ↦ ξ z ω))
    (hEval : ∀ z, ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε hR hφ hSupport hB z))
    (u : ℝ) (hu : 1 ≤ u) :
    P {ω | ∃ z ∈ Metric.closedBall x b, 66 * (physicalNoiseScale R B K / ε ^ 2) * u < |ξ z ω|} ≤
      ENNReal.ofReal ((2 * b / ε + 2) ^ 4 * (1026 * Real.exp (-(u ^ 2)))) := by
  let S := physicalNoiseScale R B K / ε ^ 2
  have hS : 0 < S := div_pos (physicalNoiseScale_pos hR hB₀ hK₀) (sq_pos_of_pos hε)
  let lift (z : Coordinates 4) := ξ (torusProjection4 1 z)
  have hProj : Continuous (torusProjection4 1) :=
    continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hClear' : 3 * ε + ε * R < (1 : ℝ) / 2 := by nlinarith only [hClear]
  obtain ⟨hNorm,hDiff⟩ := physicalPeriodicNoiseTest_bounds (L := 1) le_rfl hε hR hB₀ hK₀
    hClear' hφ hSupport hB hK
  let a := torusRepresentative4 1 x
  let l := 2 * b + ε
  let I := Fin 4 → Fin ⌈l / ε⌉₊
  let c (k : I) (i : Fin 4) := a i + (ε * (k i : ℕ) - b)
  let Bad (k : I) : Set Ω := {ω | ∃ z ∈ noiseCell4 (c k) ε, 66 * S * u < |lift z ω|}
  have hLocal (k : I) : P (Bad k) ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) :=
    W.noiseCell4_abs_gaussian_tail (fun z ↦ microscopicNoiseTest hε hR hφ hSupport hB
      (torusProjection4 1 z)) lift (fun z ↦ hEval (torusProjection4 1 z))
      (fun ω ↦ (hCont ω).comp hProj) hε hS hu hNorm (fun z w hzw ↦ hDiff z w hzw.le) (c k)
  have ha : torusProjection4 1 a = x := torusProjection4_representative 1 x
  have hCover : {ω | ∃ z ∈ Metric.closedBall x b, 66 * S * u < |ξ z ω|} ⊆ ⋃ k, Bad k := by
    rintro ω ⟨z,hz,hBad⟩
    obtain ⟨v,hv,hvnorm⟩ := exists_torusLift_norm_le 1 (z - x)
    have hvle : ‖v‖ ≤ b := hvnorm.trans (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz)
    let w : Coordinates 4 := fun i ↦ v i + b
    have hl : 0 < l := by dsimp only [l]; positivity
    have hw : w ∈ periodCell l := by
      rw [periodCell_eq_pi hl]
      refine mem_pi.mpr fun i _ ↦ ?_
      have hi := abs_le.mp ((norm_le_pi_norm v i).trans hvle)
      change 0 ≤ v i + b ∧ v i + b < 2 * b + ε
      constructor <;> linarith only [hi.1,hi.2,hε]
    obtain ⟨k,hk⟩ := exists_mem_noiseCell4_period hε hl w hw
    have hCell : a + v ∈ noiseCell4 (c k) ε := by
      refine mem_pi.mpr fun i _ ↦ ?_
      have hi := mem_pi.mp hk i (mem_univ i)
      change ε * (k i : ℕ) ≤ v i + b ∧ v i + b < ε * (k i : ℕ) + ε at hi
      change a i + (ε * (k i : ℕ) - b) ≤ a i + v i ∧ a i + v i < a i + (ε * (k i : ℕ) - b) + ε
      constructor <;> linarith only [hi.1,hi.2]
    have hView : torusProjection4 1 (a + v) = z := by
      calc
        _ = torusProjection4 1 a + torusProjection4 1 v := by
          funext i
          exact AddCircle.coe_add 1 (a i) (v i)
        _ = z := by rw [ha,hv,add_comm,sub_add_cancel]
    exact mem_iUnion.mpr ⟨k,a + v,hCell,by simpa only [lift,hView] using hBad⟩
  have hCard : (Fintype.card I : ℝ) ≤ (2 * b / ε + 2) ^ 4 := by
    have hs : 0 ≤ l / ε := by dsimp only [l]; positivity
    have hCeil := (Nat.ceil_lt_add_one hs).le
    have hCalc : l / ε + 1 = 2 * b / ε + 2 := by
      dsimp only [l]
      rw [add_div,div_self hε.ne']
      ring
    have hPow := pow_le_pow_left₀ (Nat.cast_nonneg _) (hCeil.trans_eq hCalc) 4
    simpa only [I,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hPow
  calc
    _ ≤ P (⋃ k, Bad k) := measure_mono hCover
    _ ≤ ∑ k : I, P (Bad k) := measure_iUnion_fintype_le P Bad
    _ ≤ ∑ _ : I, ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) := Finset.sum_le_sum fun k _ ↦ hLocal k
    _ = ENNReal.ofReal ((Fintype.card I : ℝ) * (1026 * Real.exp (-(u ^ 2)))) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCard (by positivity))

set_option maxHeartbeats 1200000 in
theorem exists_microscopicNoise_exponentialEnvelope_tail {γ c : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {ε R B K r : ℝ} (hε : 0 < ε) (hR : 0 ≤ R), 0 ≤ B → 0 ≤ K →
      ε * (2 * (R + 3)) < 1 → 0 < r → r ≤ c * ε → ∀ (x : UnitTorus)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
      (hB : ∀ z, |φ z| ≤ B), (∀ z w, |φ z - φ w| ≤ K * dist z w) →
      ∀ (ξ : UnitTorus → Ω → ℝ), (∀ ω, Continuous (fun z ↦ ξ z ω)) →
      (∀ z, ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε hR hφ hSupport hB z)) →
      ∀ (u : ℝ), 1 ≤ u →
      P {ω | ∃ z, (66 * (physicalNoiseScale R B K / ε ^ 2) * u) *
        Real.exp (γ * (dist z x / r)) < |ξ z ω|} ≤ ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
  let w (n : ℕ) := (2 * c + 2)^4 * ((n : ℝ) + 1)^4 * (1026 * Real.exp (-(2 * γ) * n))
  have hw (n : ℕ) : 0 ≤ w n := by dsimp only [w]; positivity
  have hSum : Summable w := by
    have h := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)^4 * Real.exp (-(2*γ)*n)) 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul 4 (show 0 < 2*γ by positivity))
    convert h.mul_left ((2*c+2)^4 * 1026 * Real.exp (2*γ)) using 1
    ext n
    simp only [w,Nat.cast_add,Nat.cast_one]
    rw [show -(2*γ)*((n:ℝ)+1) = -(2*γ)*n + -(2*γ) by ring,Real.exp_add]
    calc
      _ = ((2*c+2)^4 * ((n : ℝ)+1)^4 * (1026 * Real.exp (-(2*γ)*n))) * 1 := by ring
      _ = ((2*c+2)^4 * ((n : ℝ)+1)^4 * (1026 * Real.exp (-(2*γ)*n))) *
          (Real.exp (2*γ) * Real.exp (-(2*γ))) := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      _ = _ := by ring
  refine ⟨∑' n, w n,tsum_nonneg hw,?_⟩
  intro Ω _ P ε R B K r hε hR hB₀ hK₀ hClear hr hrc x W φ hφ hSupport hB hK ξ hCont hEval u hu
  let S := physicalNoiseScale R B K / ε ^ 2
  have hS : 0 ≤ S := div_nonneg (physicalNoiseScale_pos hR hB₀ hK₀).le (sq_nonneg _)
  let E (n : ℕ) := {ω | ∃ z ∈ Metric.closedBall x (((n : ℝ)+1)*r),
    (66 * S) * (u * Real.exp (γ * n)) < |ξ z ω|}
  have hCover : {ω | ∃ z, (66 * S * u) * Real.exp (γ * (dist z x / r)) < |ξ z ω|} ⊆ ⋃ n, E n := by
    rintro ω ⟨z,hz⟩
    let n := ⌊dist z x / r⌋₊
    have hn : (n : ℝ) ≤ dist z x / r := Nat.floor_le (div_nonneg dist_nonneg hr.le)
    have hb : z ∈ Metric.closedBall x (((n : ℝ)+1)*r) := Metric.mem_closedBall.mpr
      ((div_le_iff₀ hr).mp (Nat.lt_floor_add_one (dist z x / r)).le)
    refine mem_iUnion.mpr ⟨n,z,hb,?_⟩
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hγ.le)) (by positivity)).trans_lt hz
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (w n * Real.exp (-(u ^ 2))) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hU : 1 ≤ u * Real.exp (γ*n) := hu.trans (le_mul_of_one_le_right (zero_le_one.trans hu)
      (Real.one_le_exp (by positivity)))
    refine (microscopicNoise_local_sup_tail hε hR hB₀ hK₀ hClear (show 0 ≤ ((n : ℝ)+1)*r by positivity)
      x W hφ hSupport hB hK ξ hCont hEval (u * Real.exp (γ*n)) hU).trans (ENNReal.ofReal_le_ofReal ?_)
    have hCnt : 2 * (((n : ℝ) + 1) * r) / ε + 2 ≤ (2 * c + 2) * ((n : ℝ) + 1) := by
      have h := (div_le_iff₀ hε).2 hrc
      rw [show 2 * (((n : ℝ) + 1) * r) / ε = (2 * ((n : ℝ)+1)) * (r/ε) by ring]
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (2 * ((n : ℝ)+1)) by positivity),hn]
    have hExp : Real.exp (-((u * Real.exp (γ*n))^2)) ≤ Real.exp (-(2*γ)*n) * Real.exp (-(u^2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [mul_pow, pow_two (Real.exp (γ*n)),← Real.exp_add,show γ*(n:ℝ)+γ*n = 2*γ*n by ring]
      have h₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*γ*n)) (sq_nonneg u)
      have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ hu (n := 2)) (show 0 ≤ 2*γ*(n:ℝ) by positivity)
      nlinarith only [h₀,h₁]
    calc
      _ ≤ ((2*c+2)*((n : ℝ)+1))^4 * (1026 * (Real.exp (-(2*γ)*n) * Real.exp (-(u^2)))) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hCnt _) (mul_le_mul_of_nonneg_left hExp (by norm_num))
          (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; dsimp only [w]; ring
  refine (measure_mono hCover).trans ((measure_iUnion_le E).trans ?_)
  rw [← hSum.tsum_mul_right (Real.exp (-(u^2))),
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hw n) (Real.exp_nonneg _)) (hSum.mul_right _)]
  exact ENNReal.tsum_le_tsum hE

end FixedMass

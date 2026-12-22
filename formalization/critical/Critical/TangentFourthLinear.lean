import Critical.ModulationSparse
import Critical.ModulationWaves
import Critical.TangentFourthMoments

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockLinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open scoped ENNReal

theorem of_tested {U : Ω → H} (h : Tested P U A) :
    Major P E 2 (fun z => ‖U z‖) A := by
  obtain ⟨a,h,ha⟩ := h
  refine ⟨h.pos,a,h.meas.aestronglyMeasurable,?_,h.nn,.of_forall ha⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr (by decide)) (ENNReal.natCast_ne_top _),
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (h.nn _),
    ← ENNReal.ofReal_pow (h.nn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal h.int (.of_forall fun _ => sq_nonneg _)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h.bound) (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_pow h.pos,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (↑(2:ℕ):ℝ) ≠ 0),ENNReal.rpow_one]

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {g : ℝ} {Q : KineticMatrix}

structure Waves (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℕ) (w A : ℝ) (X : Ω → Op) : Prop where
  pos : 0 ≤ A
  bound : ∀ ds : List I, ds.length ≤ n → ∀ k : I,
    LinearWave W (fun z => bracketList ds (X z) (e k)) (price w A ds)

variable {W}

theorem Waves.rows (h : Waves W n w A X) : Rows P E 2 n w A X :=
  ⟨h.pos,fun ds hd k => of_tested (h.bound ds hd k).test⟩

theorem Waves.next (h : Waves W (n+1) w A X) (hw : 0 ≤ w) (d : I) :
    Waves W n w (A*(w*cost d)) (act d X) := by
  refine ⟨mul_nonneg h.pos (mul_nonneg hw (cost_nonneg _)),?_⟩
  intro ds hd k
  rw [← price_cons]
  exact h.bound (d::ds) (Nat.succ_le_succ hd) k

theorem Waves.of_le (h : Waves W n w A X) {l : ℕ} (hl : l ≤ n) :
    Waves W l w A X := ⟨h.pos,fun ds hd => h.bound ds (hd.trans hl)⟩

theorem Waves.plain (h : Waves W n w A X) (k : I) :
    LinearWave W (fun z => X z (e k)) A := by
  simpa only [price_empty,bracketList] using h.bound [] (Nat.zero_le n) k

theorem Waves.retest (h : Waves W n w A X) (hQ : matrixCube Q (1/8))
    (hi : i.ε * φ.radius < 1 / 2) {t : ℝ} (ht : 0 < t) (g : ℝ) :
    Rows P E 2 n w (Real.sqrt (noiseCost φ)*Real.sqrt (amplitudeSq i t g)/t*A)
      (fun z => freeNoise φ W i g z*X z) := by
  have ha := h.pos
  refine ⟨by positivity,?_⟩
  intro ds hd k
  have he (z) (M : Op) : bracketList ds (freeNoise φ W i g z * M) =
      freeNoise φ W i g z * bracketList ds M := by
    clear hd
    induction ds generalizing M with
    | nil => rfl
    | cons d ds ih => rw [bracketList,bracket_mul,free_commutes,zero_mul,zero_add,ih,bracketList]
  simp only [he,ContinuousLinearMap.mul_apply]
  refine of_tested ((repeated φ W i hQ hi ht (γ := g) rfl (h.bound ds hd k)).mono
    (le_of_eq ?_))
  unfold price
  ring

variable (W)

theorem born {l : I} {f : I → ℝ} (h : Translated M l f) (hM : Oscillates w A M)
    (hi : i.ε * φ.radius < 1 / 2) (g : ℝ) :
    Waves W 4 w (A*Real.sqrt (g^2*(energyPrice φ/i.ε^4))) (fun z => M*freeNoise φ W i g z) := by
  refine ⟨mul_nonneg hM.positive (Real.sqrt_nonneg _),?_⟩
  intro ds hd k
  have he (z) (M : Op) : bracketList ds (M*freeNoise φ W i g z) =
      bracketList ds M*freeNoise φ W i g z := by
    clear hd
    induction ds generalizing M with
    | nil => rfl
    | cons d ds ih => rw [bracketList,bracket_mul,free_commutes,mul_zero,add_zero,ih,bracketList]
  have hx : ∃ l f, Translated (bracketList ds M) l f := by
    clear he hd hM
    induction ds generalizing M l f with
    | nil => exact ⟨l,f,h⟩
    | cons d ds ih => exact ih (h.next d)
  obtain ⟨j,b,hj⟩ := hx
  simp only [he,ContinuousLinearMap.mul_apply]
  exact (atom k φ W i hj (hM.bound ds hd) hi g).reprice (le_of_eq (by unfold price;ring))

end Critical.Trajectory.FirstContact.Outer.Block


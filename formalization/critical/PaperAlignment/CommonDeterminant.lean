import PaperAlignment.CommonRadial
import Critical.MeterRatios

/-! Deterministic control of the kinetic coordinate by physical spatial decay. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonDeterminantUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance commonDeterminantProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


open Finset
variable {Q : KineticMatrix}

theorem product_two {a b c d t u : ℝ} (ha : |a| ≤ t) (hd : |d| ≤ t)
    (hu : |a-c| ≤ u) (hv : |b-d| ≤ u) :
    |a*b-c*d| ≤ 2*t*u := by
  rw [show a*b-c*d = a*(b-d) + (a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hu hd (abs_nonneg _) ((abs_nonneg _).trans hu))).trans_eq (by ring)

theorem product_four {f g : Fin 4 → ℝ} (hf : ∀ i, |f i| ≤ C) (hg : ∀ i, |g i| ≤ C)
    (he : ∀ i, |f i - g i| ≤ D) :
    |(∏ i, f i) - ∏ i, g i| ≤ 4*C^3*D := by
  have hh (i j : Fin 4) := product_two (hf i) (hg j) (he i) (he j)
  have hc := (abs_nonneg _).trans (hf 0)
  have ha : |f 0*f 1| ≤ C*C := by
    rw [abs_mul];exact mul_le_mul (hf _) (hf _) (abs_nonneg _) hc
  have hb : |g 2*g 3| ≤ C*C := by
    rw [abs_mul];exact mul_le_mul (hg _) (hg _) (abs_nonneg _) hc
  rw [Fin.prod_univ_four,Fin.prod_univ_four,mul_assoc (f 0*f 1),mul_assoc (g 0*g 1)]
  exact (product_two ha hb (hh 0 1) (hh 2 3)).trans_eq (by ring)

theorem determinant_difference (hg : ∀ i j, |G i j| ≤ C) (hq : ∀ i j, |Q i j| ≤ C)
    (he : ∀ i j, |G i j - Q i j| ≤ D) :
    |G.det-Q.det| ≤ 96*C^3*D := by
  have ht (τ : Equiv.Perm (Fin 4)) :
      |Equiv.Perm.sign τ • (∏ i, G (τ i) i) - Equiv.Perm.sign τ • (∏ i, Q (τ i) i)| ≤
        4*C^3*D := by
    have hp := product_four (fun i => hg (τ i) i) (fun i => hq (τ i) i)
      (fun i => he (τ i) i)
    rw [← smul_sub]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;>
      simpa only [hs,Units.smul_def,Units.val_one,Units.val_neg,one_smul,neg_smul,abs_neg]
        using hp
  rw [Matrix.det_apply,Matrix.det_apply,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun τ _ => ht τ)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Nat.factorial]
  linarith

theorem determinant_size (hg : ∀ i j, |G i j| ≤ C) :
    Real.sqrt G.det ≤ 10*C^2 := by
  have hc := (abs_nonneg _).trans (hg 0 0)
  have hh := determinant_difference hg (Q := 0) (D := C) (fun _ _ => by simpa using hc)
    (fun i j => by simpa using hg i j)
  rw [Matrix.det_zero,sub_zero] at hh
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [le_abs_self G.det,hh,sq_nonneg (C^2)]⟩
  exact ⟨0⟩

theorem determinant_root {δ : ℝ} (hg : ∀ i j, |G i j| ≤ C) (hq : ∀ i j, |Q i j| ≤ C)
    (he : ∀ i j, |G i j - Q i j| ≤ D)
    (hd : 0 < δ) (hl : δ ≤ Real.sqrt G.det) (hr : 0 ≤ Q.det) :
    |Real.sqrt G.det - Real.sqrt Q.det| ≤ 96*C^3*D/δ := by
  have hh := Real.sqrt_pos.mp (hd.trans_le hl)
  rw [le_div_iff₀ hd]
  refine le_trans (mul_le_mul_of_nonneg_left (hl.trans (le_add_of_nonneg_right
    (Real.sqrt_nonneg Q.det))) (abs_nonneg _)) ?_
  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg G.det) (Real.sqrt_nonneg Q.det)),
    ← abs_mul,show (Real.sqrt G.det - Real.sqrt Q.det)*(Real.sqrt G.det + Real.sqrt Q.det) = Real.sqrt G.det^2 - Real.sqrt Q.det^2 by ring,Real.sq_sqrt hh.le,Real.sq_sqrt hr]
  exact determinant_difference hg hq he

end Comparison
end Critical.Shield.Reset

import Critical.SpatialKernelFree
import Critical.JointHighMatrix

/-! The two probe temperatures need not agree.  After reserving one
fixed isotropic heat time the difference of the remaining multipliers
vanishes uniformly, including the mass and kinetic anisotropy errors. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

private theorem exp_diff {x y u : ℝ} (hx : x ≤ -u) (hy : y ≤ -u) :
    |Real.exp x - Real.exp y| ≤ |x-y| * Real.exp (-u) := by
  have hh (a b : ℝ) (ha : a ≤ -u) :
      Real.exp a - Real.exp b ≤ |a-b| * Real.exp (-u) := by
    refine le_trans (b := (a-b)*Real.exp a) ?_
      (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ha)
        (Real.exp_pos _).le (abs_nonneg _))
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [← Real.exp_add,sub_add_cancel] at h
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hh x y hx, by rw [abs_sub_comm]; exact hh y x hy⟩

def reservedTime : ℝ := 1/128
theorem reserved_pos : 0 < reservedTime := by norm_num [reservedTime]

def kernelGain (a : HeatSymbol) (S t τ : ℝ) (k : Grid 4) :=
  Real.exp (-(S/4)*a.ω k+t*reservedTime*frequency k) -
  Real.exp (-(t*τ)*frequency k+t*reservedTime*frequency k)

theorem gain_le {G : KineticMatrix} (hG : matrixCube G (1/8))
    (he : matrixCube G ε) (hε : 0 ≤ ε) {S : ℝ} (ht : 0 < t)
    (hl : t ≤ 4*S) (hu : S ≤ t) (hτ : 1/16 ≤ τ) (k : Grid 4) :
    |kernelGain (matrixHeat G hG) S t τ k| ≤ t + 64*(ε + |S/t-4*τ|) := by
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 < S := by linarith
  have hb : 1 + frequency k ≤ 2*matrixSymbol G k := (matrixHeat G hG).lower k
  have hh : |matrixSymbol G k - (1+frequency k)| ≤ 4*ε*frequency k := he.bound hε k
  have h₀ := mul_nonneg ht.le hf
  let u := t*frequency k / 64
  refine le_trans (exp_diff (u := u) ?_ ?_) ?_
  · change -(S/4)*matrixSymbol G k + t*reservedTime*frequency k ≤ _
    unfold reservedTime u
    linarith only [mul_le_mul_of_nonneg_left hb hs.le,
      mul_le_mul_of_nonneg_right hl hf,h₀,hs]
  · unfold reservedTime u
    linarith only [mul_le_mul_of_nonneg_left hτ h₀,h₀]
  change |-(S/4)*matrixSymbol G k + t*reservedTime*frequency k -
    (-(t*τ)*frequency k+t*reservedTime*frequency k)| * Real.exp (-u) ≤ _
  rw [add_sub_add_right_eq_sub]
  have h₁ : |-(S/4)*matrixSymbol G k - -(t*τ)*frequency k| ≤
      t + (ε + |S/t-4*τ|)*(t*frequency k) := by
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hs.le
    have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 hs.le
    have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg hε hf)
    have h₅ := mul_le_mul_of_nonneg_right (neg_le_abs (S/t-4*τ)) h₀
    have h₆ := mul_le_mul_of_nonneg_right (le_abs_self (S/t-4*τ)) h₀
    have h₇ := mul_nonneg (abs_nonneg (S/t-4*τ)) h₀
    have h₈ : S/t*(t*frequency k) = S*frequency k := by
      rw [← mul_assoc,div_mul_cancel₀ _ ht.ne']
    rw [abs_le]
    constructor <;> linarith only [h₂,h₃,h₄,h₅,h₆,h₇,h₈,hu,hs]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [add_mul,mul_assoc (ε+_),mul_comm 64]
  refine add_le_add (mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.mpr (by
    unfold u; linarith))) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he' := Real.add_one_le_exp u
  unfold u at *
  linarith only [he']

theorem gain_limit {a : ℕ → HeatSymbol} {S T : ℕ → ℝ} {G : ℕ → KineticMatrix}
    (hG : ∀ n, matrixCube (G n) (1/8)) (hg : Tendsto G atTop (𝓝 1))
    (ha : ∀ n, a n = matrixHeat (G n) (hG n)) (ht : ∀ n, 0 < T n)
    (h₀ : Tendsto T atTop (𝓝 0)) (hl : ∀ n, T n ≤ 4*S n) (hu : ∀ n, S n ≤ T n)
    (hτ : 1/16 ≤ τ) (hσ : Tendsto (fun n => S n/T n) atTop (𝓝 (4*τ))) :
    ∃ D : ℕ → UnitTorusOperator, Tendsto D atTop (𝓝 0) ∧ ∀ n u k,
      (torusOperatorFourierBasis 1).repr (D n u) k =
      (kernelGain (a n) (S n) (T n) τ k:ℂ)*(torusOperatorFourierBasis 1).repr u k := by
  obtain ⟨ε,hε,he⟩ := cube_error hg
  let C n := T n + 64*(ε n + |S n/T n-4*τ|)
  have hc n : 0 ≤ C n := by
    have := ht n
    have := (he n).1
    unfold C
    positivity
  have hb n k : ‖(kernelGain (a n) (S n) (T n) τ k:ℂ)‖ ≤ C n := by
    rw [Complex.norm_real,Real.norm_eq_abs,ha n]
    exact gain_le (hG n) (he n).2 (he n).1 (ht n) (hl n) (hu n) hτ k
  refine ⟨fun n => torusFourierMultiplier _ (hc n) (hb n),?_,
    fun _ _ _ => torusFourierMultiplier_repr _ _ _ _ _⟩
  have hz : Tendsto C atTop (𝓝 0) := by
    simpa [C] using h₀.add ((hε.add ((hσ.sub_const (4*τ)).abs)).const_mul 64)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => torusFourierMultiplier_norm_le _ (hc n) (hb n)) hz

end Critical.Shield.Spatial

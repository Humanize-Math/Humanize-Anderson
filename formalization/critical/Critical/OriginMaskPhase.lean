import Critical.OriginMaskDecay

/-! A pair of opposite Fourier directions cancels to second order
about an arbitrary cell centre on the torus. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Alarm Alarm.Mass Set

def turn (k : I) (x : UnitTorus) := conj (Outer.Modulation.phase k x)

def dif (k : I) (x : UnitTorus) := turn k x • e k - e 0

def LocalizedSource (x : UnitTorus) (σ C : ℝ) (f : H) :=
  ∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ C*(1+dist y x/σ)^2

variable {σ : ℝ}

theorem phase_norm (k : I) (x : UnitTorus) : ‖Outer.Modulation.phase k x‖ = 1 := by
  simp [Outer.Modulation.phase,torusFourierMonomial,norm_prod,Circle.norm_coe]

theorem turn_norm (k : I) (x : UnitTorus) : ‖turn k x‖ = 1 := by
  rw [turn,RCLike.norm_conj,phase_norm]

theorem mode_value (k : I) :
    ⇑(e k) =ᵐ[(volume : Measure UnitTorus)] Outer.Modulation.phase k := by
  filter_upwards [torusOperatorMode_coe (L := 1) k] with y hy
  rw [hy]
  simp [Outer.Modulation.phase,torusOperatorModeFn,torusFourierMonomial]

theorem dif_value (k : I) (x : UnitTorus) :
    ⇑(dif k x) =ᵐ[(volume : Measure UnitTorus)] fun y => turn k x * Outer.Modulation.phase k y - 1 := by
  filter_upwards [Lp.coeFn_sub (turn k x • e k) (e 0),Lp.coeFn_smul (turn k x) (e k),
    mode_value k,unit_ae] with y he hq hm hu
  rw [dif,he,Pi.sub_apply,hq,Pi.smul_apply,hm]
  change e 0 y = 1 at hu
  rw [hu,smul_eq_mul]

theorem plane_source (hs : 0 < σ) (k : I) (x : UnitTorus) :
    LocalizedSource x σ 1 (e k) := by
  filter_upwards [mode_value k] with y hy
  rw [hy,phase_norm,one_mul]
  exact one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg hs.le))

theorem turn_diff (hk : squareSum (periodicFrequency 1 k) ≤ 128) (x y : UnitTorus) :
    ‖turn k x * Outer.Modulation.phase k y - 1‖ ≤ 128*dist y x := by
  have he : turn k x * Outer.Modulation.phase k x = 1 := by
    rw [turn,Complex.conj_mul',phase_norm]
    norm_num
  rw [← he,← mul_sub,norm_mul,turn_norm,one_mul]
  exact Outer.Modulation.spatial k hk y x

theorem dif_source (hs : 0 < σ) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (x : UnitTorus) : LocalizedSource x σ (128*σ) (dif k x) := by
  filter_upwards [dif_value k x] with y hy
  rw [hy]
  refine (turn_diff hk x y).trans ?_
  have hd : 0 ≤ dist y x/σ := by positivity
  have he : dist y x/σ ≤ (1+dist y x/σ)^2 := by nlinarith
  exact le_trans (le_of_eq (by field_simp; ring : 128*dist y x = 128*σ*(dist y x/σ)))
    (mul_le_mul_of_nonneg_left he (by positivity))

theorem dif_pair (hs : 0 < σ) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (x : UnitTorus) : LocalizedSource x σ (128^2*σ^2) (dif k x + dif (-k) x) := by
  filter_upwards [Lp.coeFn_add (dif k x) (dif (-k) x),dif_value k x,dif_value (-k) x]
    with y he hp hn
  let u := turn k x*Outer.Modulation.phase k y
  have hu : u*conj u = 1 := by
    rw [Complex.mul_conj',show ‖u‖ = 1 by unfold u; rw [norm_mul,turn_norm,phase_norm,mul_one]]
    norm_num
  have hh (z) : Outer.Modulation.phase (-k) z = conj (Outer.Modulation.phase k z) :=
    congrArg (fun f : C(UnitTorus,ℂ) => f z) (torusFourierMonomial_neg k)
  have hc : turn (-k) x*Outer.Modulation.phase (-k) y = conj u := by
    rw [turn,hh,hh]
    exact (map_mul _ _ _).symm
  have hd : u-1+(conj u-1) = -((u-1)*conj (u-1)) := by
    rw [map_sub,map_one]
    linear_combination hu
  rw [he,Pi.add_apply,hp,hn,hc,hd,norm_neg,norm_mul,RCLike.norm_conj,← sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (turn_diff hk x y) 2).trans ?_
  have hh' : 128*dist y x ≤ 128*σ*(1+dist y x/σ) := by
    rw [mul_add,mul_one,mul_assoc 128 σ, mul_div_cancel₀ _ hs.ne']
    linarith
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hh' 2

end Critical.Shield.Method.Vary.Gauge.Shot

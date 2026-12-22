import Critical.TransitHeatRecover

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatHalfInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


variable {τ : ℝ} (hτ : 0 < τ) (n : ℕ)

def wave (l : ℕ) := torusFourierHeat (L := 1) (τ/n*l) (by positivity)

def decay (τ : ℝ) (n : ℕ) (k : Grid 4) :=
  Real.exp (-(τ/n*squareSum (periodicFrequency 1 k)))

local notation "B₀" => torusOperatorFourierBasis 1

private theorem coeff_recover (u : ℕ → UnitTorusL2) (k : Grid 4) :
    (B₀).repr (recover n u) k = recover n (fun l => (B₀).repr (u l) k) := by
  simp only [HilbertBasis.repr_apply_apply]
  exact recover_map n u (innerSL ℂ ((B₀) k))

theorem wave_coeff (l : ℕ) (u : UnitTorusL2) (k : Grid 4) :
    (B₀).repr (wave hτ n l u) k = (decay τ n k:ℂ)^l * (B₀).repr u k := by
  rw [wave,torusFourierHeat_repr,torusHeatSymbol,decay,← Complex.ofReal_pow,← Real.exp_nat_mul,
    Complex.ofReal_exp]
  push_cast
  ring_nf

theorem loss (u : UnitTorusL2) :
    ‖wave hτ n n u - recover n (fun l => wave hτ n l (wave hτ n (2*n) u))‖ ≤
      (7/8:ℝ)^n * ‖u‖ := by
  let p := decay τ n
  let m (k) : ℂ := ((p k ^ n - scalar n (p k) * p k ^ (2*n):ℝ):ℂ)
  have he (k) : ‖m k‖ ≤ (7/8:ℝ)^n := by
    have hc : 0 ≤ squareSum (periodicFrequency 1 k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold m p
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact error n _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb : 0 ≤ (7/8:ℝ)^n := by positivity
  let T : UnitTorusOperator := torusFourierMultiplier m hb he
  have ht : wave hτ n n u - recover n (fun l => wave hτ n l (wave hτ n (2*n) u)) = T u := by
    apply (B₀).repr.injective
    ext k
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply,wave_coeff,coeff_recover]
    simp only [wave_coeff,recover_scalar,T,torusFourierMultiplier_repr]
    unfold m p
    push_cast
    ring
  rw [ht]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le m hb he) (norm_nonneg _))

theorem wave_heat (hn : 0 < n) :
    wave hτ n n = torusFourierHeat (L := 1) τ hτ.le := by
  unfold wave
  congr 1
  exact div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)

theorem wave_double (hn : 0 < n) :
    wave hτ n (2*n) = torusFourierHeat (L := 1) (2*τ) (by positivity) := by
  unfold wave
  congr 1
  push_cast
  field_simp
  ring

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary

import Critical.AnnulusFrozenActual
import Critical.AnnulusEvenExcess
import Critical.AnnulusScalarLaw

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenGaussianInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical

def noisePrice := (eLpNorm (fun x : ℝ => x) 256 (gaussianReal 0 1)).toReal

theorem standard_bound : Bound (gaussianReal 0 1) 256 (fun x : ℝ => x) noisePrice := by
  have hh := Channel.standard_moments 256
  refine ⟨ENNReal.toReal_nonneg,hh.1,?_⟩
  rw [noisePrice,ENNReal.ofReal_toReal]
  · norm_num
  · simpa only [Nat.cast_ofNat] using hh.2.ne

theorem standard_tail [IsProbabilityMeasure μ] {G : α → ℝ}
    (hg : μ.map G = gaussianReal 0 1) {K : ℝ} (hk : 2 ≤ K) :
    μ.real {x | K < ‖G x‖} ≤ Real.exp (-256*(K^2/1024)) := by
  have hp : 0 ≤ K := by linarith
  have he (t : ℝ) : mgf G μ t = Real.exp (t^2/2) := by
    simpa using mgf_gaussianReal hg t
  have ht (t : ℝ) : Integrable (fun x => Real.exp (t*G x)) μ := by
    by_contra hn
    have hz : mgf G μ t = 0 := integral_undef hn
    rw [he] at hz
    exact (Real.exp_pos _).ne' hz
  have h₁ := measure_ge_le_exp_mul_mgf K hp (ht K)
  have h₂ := measure_le_le_exp_mul_mgf (-K) (neg_nonpos.mpr hp) (ht (-K))
  rw [he,← Real.exp_add,show -K*K + K^2/2 = -K^2/2 by ring] at h₁
  rw [he,← Real.exp_add,show - -K * -K + (-K)^2/2 = -K^2/2 by ring] at h₂
  have hh : {x | K < ‖G x‖} ⊆ {x | K ≤ G x} ∪ {x | G x ≤ -K} := by
    intro x hx
    rw [Set.mem_setOf,Real.norm_eq_abs,lt_abs] at hx
    exact hx.imp (fun h => h.le) (fun h => show G x ≤ -K by linarith)
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  rw [← two_mul,show -256*(K^2/1024) = K^2/4 + (-K^2/2) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((show 2 ≤ K^2/4+1 by nlinarith).trans
    (Real.add_one_le_exp _)) (Real.exp_pos _).le

theorem scalar_law (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {n : ℕ} {u : Channel.Directions n} (hu : ‖u‖ = 1) :
    MeasurePreserving (scalar u) (tapeLaw W) (gaussianReal 0 1) := by
  refine ⟨scalar_meas u,?_⟩
  rw [tapeLaw,Measure.map_map (scalar_meas _) (project_meas W)]
  change (ν₀).map ((Channel.joint W n).read u) = _
  rw [(Channel.joint W n).law,hu]
  norm_num

def excess {n : ℕ} (u : Channel.Directions n) (K : ℝ) :=
  {z | K < ‖scalar u z‖}.indicator (fun z => ‖scalar u z‖)

theorem excess_meas {n : ℕ} (u : Channel.Directions n) (K : ℝ) :
    Measurable (excess u K) :=
  (scalar_meas u).norm.indicator (measurableSet_lt measurable_const (scalar_meas u).norm)

theorem excess_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {n : ℕ} {u : Channel.Directions n} (hu : ‖u‖ = 1) {K : ℝ} (hk : 2 ≤ K) :
    Bound (tapeLaw W) 128 (excess u K) (noisePrice * Real.exp (-(K^2/1024))) := by
  have hh := scalar_law W hu
  have hb : Bound (tapeLaw W) 256 (fun z => ‖scalar u z‖) noisePrice :=
    (standard_bound.lift _ hh).norm
  exact (hb.short _ (standard_tail hh.map_eq hk)).indicator
    (measurableSet_lt measurable_const (scalar_meas u).norm)

end Pieces
end Critical.Tangent.Even

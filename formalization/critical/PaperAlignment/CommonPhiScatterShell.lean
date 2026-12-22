import PaperAlignment.CommonPhiScatterBand

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiScatterShellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

variable {n σ : ℝ}

open TwoLoop.Return
variable {k : Grid 4}

def shellFactor : ℝ := (2*Real.exp 1)^2 * Real.exp 1

theorem scalar_shell (a : RealAxis.HeatSymbol) (ht : 0 < t) (k : Grid 4) {r : ℝ}
    (hl : Real.exp r ≤ massiveFrequency 1 k) (hu : massiveFrequency 1 k ≤ Real.exp (r+1)) :
    cutoffGreenSymbol t (a.ω k)^2 ≤
      shellFactor * Real.exp (-(r+1))^2 *
        freeHeatSymbol (Real.exp (-(r+1))) (massiveFrequency 1 k) := by
  let w := massiveFrequency 1 k
  let T := Real.exp (-(r+1))
  have he : T*w ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hw : 1 ≤ Real.exp 1 * freeHeatSymbol T w := by
    rw [freeHeatSymbol,←Real.exp_add,Real.one_le_exp_iff,neg_mul]
    linarith only [he]
  have hp := Real.exp_pos r
  have hx : cutoffGreenSymbol t (a.ω k) ≤ 2*Real.exp 1*T := by
    have hu' : 1-freeHeatSymbol t (a.ω k) ≤ 1 := sub_le_self _ (freeHeatSymbol_pos _ _).le
    rw [cutoffGreenSymbol,div_le_iff₀ (a.pos k),
      show 2*Real.exp 1*T = 2/Real.exp r by
        unfold T
        rw [mul_assoc,←Real.exp_add,show 1 + -(r+1) = -r by ring,Real.exp_neg,div_eq_mul_inv]]
    refine hu'.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    exact hl.trans (a.lower k)
  refine (pow_le_pow_left₀ (cutoffGreenSymbol_pos ht (a.pos k)).le hx 2).trans ?_
  refine (le_mul_of_one_le_right (sq_nonneg _) hw).trans_eq ?_
  unfold shellFactor T w
  ring

theorem shell_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : RealAxis.HeatSymbol) {t : ℝ}, 0 < t →
      ∀ (j : ℕ) (s : Finset (Grid 4)),
      (∀ k ∈ s, Real.exp j ≤ massiveFrequency 1 k ∧ massiveFrequency 1 k ≤ Real.exp ((j:ℝ)+1)) →
      ∑ k ∈ s, cutoffGreenSymbol t (a.ω k)^2 ≤ C := by
  obtain ⟨C,hC,h⟩ := trace_bound
  have hh : 0 < shellFactor := by unfold shellFactor; positivity
  refine ⟨shellFactor*C+1,by positivity,?_⟩
  intro a t ht j s hs
  let T := Real.exp (-((j:ℝ)+1))
  have hT : 0 < T := Real.exp_pos _
  have hu : T ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) j])
  refine (Finset.sum_le_sum (s:=s)
    (fun k hk => scalar_shell a ht k (hs k hk).1 (hs k hk).2)).trans ?_
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h s T hT hu) (by positivity)).trans ?_
  refine le_add_of_le_of_nonneg ?_ zero_le_one
  change shellFactor*T^2*(C*(1/T^2)) ≤ _
  apply le_of_eq
  field_simp
  <;> ring

end Micro
end PhiPlane
end Critical.Shield.Prescribed

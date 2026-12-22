import PaperAlignment.CommonPhiBandWave

import Critical.LoopTrace

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiScatterBandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def insideBand (a : RealAxis.HeatSymbol) (t σ n : ℝ) (k : Grid 4) :=
  Real.log n / 4 < t*a.ω k ∧ σ^2 * massiveFrequency 1 k ≤ n

theorem finite_band (a : RealAxis.HeatSymbol) (t n : ℝ) (hσ : 0 < σ) :
    {k | insideBand a t σ n k}.Finite := by
  have hh := (origin_series zero_lt_one).summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (Real.exp_pos (-(n/σ^2))))
  change {k | ¬multiplier 1 1 k < Real.exp (-(n/σ^2))}.Finite at hh
  refine hh.subset ?_
  intro k hk
  have he : massiveFrequency 1 k ≤ n/σ^2 := (le_div_iff₀' (sq_pos_of_pos hσ)).mpr hk.2
  simp only [Set.mem_setOf,not_lt]
  refine le_trans (b:=freeHeatSymbol 1 (massiveFrequency 1 k)) ?_ ?_
  · rw [freeHeatSymbol,neg_mul,one_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg he)
  · rw [multiplier,inv_one,one_pow,one_mul,freeHeatSymbol,massiveFrequency]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr zero_le_one))

def bandSet (a : RealAxis.HeatSymbol) (t n : ℝ) (hσ : 0 < σ) : Finset (Grid 4) :=
  (finite_band a t n hσ).toFinset

@[simp] theorem mem_bandSet {hσ : 0 < σ} :
    k ∈ bandSet a t n hσ ↔ insideBand a t σ n k := Set.Finite.mem_toFinset _

open private Screen.parseval from Critical.GapSymbol

theorem band_sum (a : RealAxis.HeatSymbol) (t n : ℝ) (hσ : 0 < σ)
    (u : UnitTorusL2) :
    ‖band a t σ n u‖^2 =
      ∑ k ∈ bandSet a t n hσ, ‖(torusOperatorFourierBasis 1).repr u k‖^2 := by
  have hp := Screen.parseval (band a t σ n u)
  have he : ∀ k ∉ bandSet a t n hσ, ‖(torusOperatorFourierBasis 1).repr (band a t σ n u) k‖^2 = 0 := by
    intro k hk
    have hh : ¬insideBand a t σ n k := fun hi => hk (mem_bandSet.mpr hi)
    unfold insideBand at hh
    rw [band,torusFourierMultiplier_repr,bandWeight,if_neg hh]
    simp
  rw [←hp.tsum_eq,tsum_eq_sum he]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hh := mem_bandSet.mp hk
  unfold insideBand at hh
  rw [band,torusFourierMultiplier_repr,bandWeight,if_pos hh]
  simp

end Micro
end PhiPlane
end Critical.Shield.Prescribed

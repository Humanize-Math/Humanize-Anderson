import Critical.AnnulusFrozenFault
import Critical.AnnulusFrozenVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenSafeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open Tangent
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable {k : ℕ}

def frozenGood (j : ℕ) (z : ℕ → Ω) := h.Dry z ∧ ∀ l < j, h.FrozenClean l z
def frozenSafe (k : ℕ) :=
  (((h.deck 0 ∘ restore W) ⁻¹' h.clipTape) ∪
    ⋃ j ∈ Finset.range k, (h.deck j ∘ restore W) ⁻¹' h.frozenFaultTape j)ᶜ

theorem frozenSafe_meas (hk : k ≤ s.grid.k) : MeasurableSet (h.frozenSafe k) := by
  refine MeasurableSet.compl (MeasurableSet.union
    (h.clip_meas.preimage ((h.deck_measurable 0).comp (restore_measurable W))) ?_)
  exact (Finset.range k).measurableSet_biUnion (fun j hj =>
    (h.frozenFault_meas ((Finset.mem_range.mp hj).trans_le hk)).preimage
      ((h.deck_measurable j).comp (restore_measurable W)))

theorem frozenSafe_good {z : ℕ → Ω} (hz : z ∈ h.frozenSafe k) : h.frozenGood k z :=
  ⟨h.dry_of_pass (fun he => hz (Or.inl he)), fun j hj =>
    h.frozenClean_of_pass j (fun he => hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,he⟩)))⟩

def FrozenExclusion (k : ℕ) (D : ℝ) : Prop :=
  ∀ j < k, ∀ i, (supply P).real (h.enlargedFailure j i) ≤ Real.exp (-(D+13)*A)

private theorem time_count (s : Gauge W φ m B A) (ha : |q.setup.loss.K| ≤ A) :
    (s.grid.k:ℝ) ≤ Real.exp (5*A) := by
  refine s.grid.count.trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) s.pos.le).trans ?_)
  have hz := Real.add_one_le_exp (5*A/2)
  rw [show 5*A = 5*A/2+5*A/2 by ring,Real.exp_add]
  exact mul_self_le_mul_self s.pos.le (by linarith only [hz,s.pos])

theorem frozenSafe_price {D : ℝ} (hk : k ≤ s.grid.k) (hH : m.H ≤ 104) (ha : |q.setup.loss.K| ≤ A)
    (hc : (supply P).real (changed φ (Seed.copy W 0) (B/2) h.data.i) ≤
      Real.exp (-(D+3)*A)) (he : h.FrozenExclusion k D) :
    (ν₀).real (h.frozenSafe k)ᶜ ≤ Real.exp (-(D+2)*A) := by
  let T := Real.exp (5*A)
  let F := Real.exp (-(D+13)*A)
  have ht : 0 ≤ T := (Real.exp_pos _).le
  have hf : 0 ≤ F := (Real.exp_pos _).le
  have hl (j) (hj : j ∈ Finset.range k) :
      (ν₀).real ((h.deck j ∘ restore W) ⁻¹' h.frozenFaultTape j) ≤ T*F := by
    have hu := Finset.mem_range.mp hj
    have hh := hu.trans_le hk
    refine (h.frozenFault_price hh hH).trans ((Finset.sum_le_sum
      (fun i _ => he j hu i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn := cell_count s.grid j hh (by norm_num) (s.start 0).hb
      (record_length s.pos 0).ge s.pos.le (s.start 0).offset q.setup.short
    rw [record_length] at hn
    exact mul_le_mul_of_nonneg_right hn hf
  have hb : (ν₀).real (⋃ j ∈ Finset.range k, (h.deck j ∘ restore W) ⁻¹' h.frozenFaultTape j) ≤
      Real.exp (-(D+3)*A) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hl).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hi : (k:ℝ) ≤ s.grid.k := by exact_mod_cast hk
    refine (mul_le_mul_of_nonneg_right (hi.trans (time_count s ha)) (mul_nonneg ht hf)).trans_eq ?_
    unfold T F
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [frozenSafe,compl_compl]
  refine (measureReal_union_le _ _).trans ((add_le_add (h.clip_probability.le.trans hc) hb).trans ?_)
  rw [← two_mul]
  have h₂ : 2 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Gauge.Room
end Critical.Shield.Method.Vary


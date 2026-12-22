import PaperAlignment.CommonPhiScatterShell

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiScatterMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem scale_trace :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : RealAxis.HeatSymbol) {t : ℝ}, 0 < t →
      ∀ (M : ℕ) (s : Finset (Grid 4)),
      (∀ k ∈ s, massiveFrequency 1 k < Real.exp M) →
      ∑ k ∈ s, cutoffGreenSymbol t (a.ω k)^2 ≤ M*C := by
  obtain ⟨C,hC,h⟩ := shell_bound
  refine ⟨C,hC,?_⟩
  intro a t ht M
  induction M with
  | zero =>
    intro s hs
    have he : s = ∅ := by
      ext k
      simp
      intro hk
      have hh := hs k hk
      rw [Nat.cast_zero,Real.exp_zero] at hh
      exact not_lt_of_ge (massiveFrequency_ge 1 k) hh
    simp [he]
  | succ M ih =>
    intro s hs
    let P (k : Grid 4) := massiveFrequency 1 k < Real.exp M
    rw [←Finset.sum_filter_add_sum_filter_not s P,Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih _ (fun k hk => (Finset.mem_filter.mp hk).2)) (h a ht M _ ?_)
    intro k hk
    obtain ⟨hk,hh⟩ := Finset.mem_filter.mp hk
    exact ⟨le_of_not_gt hh,by simpa only [Nat.cast_succ] using (hs k hk).le⟩

theorem band_trace :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : RealAxis.HeatSymbol) {t : ℝ}, 0 < t →
      ∀ n : ℕ, 1 ≤ n → ∀ i : Cutoff, i.length ≤ (n:ℝ)+1 →
      ∑ k ∈ bandSet a t n i.positive, cutoffGreenSymbol t (a.ω k)^2 ≤ C*n := by
  obtain ⟨C,hC,h⟩ := scale_trace
  refine ⟨5*C,by positivity,?_⟩
  intro a t ht n hn i hi
  refine (h a ht (5*n) _ ?_).trans_eq (by push_cast; ring)
  intro k hk
  have hh := (mem_bandSet.mp hk).2
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : massiveFrequency 1 k ≤ (n:ℝ)*Real.exp (2*i.length) := by
    rw [←Seed.inv_sq,mul_one_div,le_div_iff₀' (sq_pos_of_pos i.positive)]
    exact hh
  have h₂ : (n:ℝ) < Real.exp n := by linarith only [Real.add_one_le_exp n]
  refine h₁.trans_lt ((mul_lt_mul_of_pos_right h₂ (Real.exp_pos _)).trans_le ?_)
  rw [←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [hi,h₀]

end Micro
end PhiPlane
end Critical.Shield.Prescribed

import PaperAlignment.FormLastPrice
import PaperAlignment.FormLastSlots

/-! Square sums on each fixed observation ball for all retained inputs. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance latestSeriesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace FinalRow

open Classical OffBall.Source.Rows

open RealAxis.HeatSymbol
variable {σ D A c : ℝ} {hσ : 0 < σ}
variable {g : Frame Ω m} {x : ℕ → ℝ}

open Removal

def Geometric (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (f : ℕ → Frame Ω m) (x : ℕ → ℝ) (hσ : 0 < σ) (E : ℕ → Set (ℕ → Ω)) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℕ, ∀ᶠ n in atTop, ∀ z ∈ E n,
    ∑ i ∈ cells (f n) (x n) u, peak (f n) (x n) hσ i (restore W z)^2 ≤
      9*3^4+K*(1+4*(u:ℝ))^5

def CompactEnergy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (f : ℕ → Frame Ω m) (x : ℕ → ℝ) (hσ : 0 < σ) (E : ℕ → Set (ℕ → Ω)) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, 1 ≤ M → ∀ᶠ n in atTop, ∀ z ∈ E n,
    energy (f n) (x n) hσ M (restore W z) ≤ K * (1+Real.log (2+M))^5

theorem series {C : ℝ} (hx : Along f x) (hc : 0 < c) (hg : 0 ≤ p) (hd : 1024 ≤ D)
    (ha : 0 ≤ A) (hu : ∀ᶠ n in atTop, ∀ i ω, peak (f n) (x n) hσ i ω ≤ C)
    (hv : ∀ j, ∀ᶠ n in atTop, ∀ z ∈ E n, z ∉ excess W f x hσ D A p c j n) :
    Geometric W f x hσ E := by
  let T (k : ℕ) := debit D A (p+1) c k
  let K := max (C^2) (9*(Real.exp 1)^2)
  have hk : 0 ≤ K := (sq_nonneg _).trans (le_max_left _ _)
  let F := limitPrice D A (p+1) c
  have hf : 0 ≤ F := by unfold F limitPrice; positivity
  refine ⟨K*F,mul_nonneg hk hf,?_⟩
  intro u
  have he (k : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ E n,
      restore W z ∉ crowded (f n) (x n) hσ (T k) u k := by
    simpa only [excess,T,Nat.unpair_pair,Set.mem_preimage] using hv (Nat.pair u k)
  have he' : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (4*u+1), ∀ z ∈ E n,
      restore W z ∉ crowded (f n) (x n) hσ (T k) u k :=
    (eventually_all_finset _).mpr (fun k _ => he k)
  filter_upwards [hu,he'] with n hn hn' z hz
  refine window_series (C := C) (K := K) (B := F)
    (cells (f n) (x n) u) (fun i => peak (f n) (x n) hσ i (restore W z))
    (fun i => peak_nonneg _ _ _ i _) (fun i => hn i (restore W z))
    (le_max_left _ _) (le_max_right _ _) hf (cells_count _ _ (unit (g := f n) (hx n)) _) ?_
  intro k hk'
  have h₀ : (((cells (f n) (x n) u).filter
      (fun i => 3*level k < peak (f n) (x n) hσ i (restore W z))).card:ℝ) ≤ T k :=
    le_of_not_gt (hn' k hk' z hz)
  exact (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans (counted hc
    (by linarith : 0 ≤ p+1) hd ha k)

theorem compact (h : Geometric W f x hσ E) : CompactEnergy W f x hσ E := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨9*3^4+K*5^5,by positivity,?_⟩
  intro M hm
  have h₀ : 0 ≤ Real.log (2+M) := Real.log_nonneg (by linarith)
  have ha : 1 ≤ 1+Real.log (2+M) := by linarith only [h₀]
  have hc : 1+4*(span 0 M:ℝ) ≤ 5*(1+Real.log (2+M)) := by
    rw [span,zero_add]
    linarith only [Nat.ceil_lt_add_one h₀,h₀]
  filter_upwards [hh (span 0 M)] with n hn z hz
  refine (Finset.sum_le_sum_of_subset_of_nonneg (inBall_subset (f n) (x n) hm)
    (fun _ _ _ => sq_nonneg _)).trans ((hn z hz).trans ?_)
  rw [add_mul _ (K*5^5),mul_assoc K,← mul_pow]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ha))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hK)

end FinalRow
end Critical.Shield.Alarm.Selection

import Critical.LoopJetRate
import Critical.LoopJetUniform
import Critical.LoopScalar
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise differentiation of the infinite Wick series. Heat time
and kinetic reference stay fixed along the logarithmic variation. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes
variable {L τ : ℝ} {Q : KineticMatrix}
local notation "I" => Grid 4

def firstJet (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (k : I) :=
  change m ε k * cutoffGreenSymbol τ (matrixSymbol Q k)

private theorem logarithmic {F G : ℝ → I → ℝ} {u : I → ℝ}
    (hu : Summable u) (hf : Summable (F L⁻¹))
    (hd : ∀ k t, HasDerivAt (fun h => F (L⁻¹ * Real.exp (-h)) k)
      (G (L⁻¹ * Real.exp (-t)) k) t)
    (hb : ∀ k t, t ∈ Icc (-1:ℝ) 1 → |G (L⁻¹ * Real.exp (-t)) k| ≤ u k) :
    HasDerivAt (fun h => ∑' k, F (L⁻¹ * Real.exp (-h)) k) (∑' k, G L⁻¹ k) 0 := by
  have hz : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num,zero_lt_one⟩
  have hh := hasDerivAt_tsum_of_isPreconnected
    (g := fun k h => F (L⁻¹ * Real.exp (-h)) k)
    (g' := fun k h => G (L⁻¹ * Real.exp (-h)) k)
    hu isOpen_Ioo isPreconnected_Ioo (fun k t _ => hd k t)
    (fun k t ht => (Real.norm_eq_abs _).trans_le (hb k t (Ioo_subset_Icc_self ht)))
    hz (by simpa only [neg_zero,Real.exp_zero,mul_one] using hf) hz
  simpa only [neg_zero,Real.exp_zero,mul_one] using hh

theorem series_derivative :
    ∀ᶠ L : ℝ in atTop, ∀ {τ : ℝ} {Q : KineticMatrix},
      0 < τ → τ ≤ 1 → matrixCube Q (1/8) →
      HasDerivAt (fun h => ∑' k, first m (L⁻¹ * Real.exp (-h)) τ Q k)
        (∑' k, firstJet m L⁻¹ τ Q k) 0 ∧
      HasDerivAt (fun h => sumZ m (L⁻¹ * Real.exp (-h)) τ Q) (jetSum m L⁻¹ τ Q) 0 := by
  obtain ⟨_,_,h⟩ := first_control m
  filter_upwards [uniform_change m,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*m.radius)]
    with L hv hl hx
  intro τ Q ht hu hQ
  obtain ⟨U,hU,hb⟩ := hv
  have hg (k : I) : cutoffGreenSymbol τ (matrixSymbol Q k) ∈ Icc (0:ℝ) 1 :=
    ⟨(cutoffGreenSymbol_pos ht ((matrixHeat Q hQ).pos k)).le,
      (cutoffGreenSymbol_le_time ((matrixHeat Q hQ).pos k)).trans hu⟩
  have hf := (h hl hx ht hu hQ).1
  constructor
  · refine logarithmic (F := fun ε => first m ε τ Q) (G := fun ε => firstJet m ε τ Q)
      hU hf (fun k t => (change_at m _ t k).mul_const _) ?_
    intro k t hh
    dsimp only [firstJet]
    rw [abs_mul,abs_of_nonneg (hg k).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg k).2).trans (hb k t hh)
  have hi : Summable (lattice m L⁻¹ τ Q) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hf.mul_left 4)
    · intro k
      have hh := covariance_nn m L⁻¹ k
      unfold lattice
      dsimp only
      positivity
    intro k
    have hc : covariance m L⁻¹ k ∈ Icc (0:ℝ) 1 := spectrum_range _ _
    unfold lattice first
    rw [← mul_assoc (4:ℝ)]
    exact mul_le_mul (by nlinarith only [hc.1,hc.2]) (pow_le_of_le_one (hg k).1 (hg k).2
      (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _) (mul_nonneg (by norm_num) hc.1)
  refine logarithmic (F := fun ε => lattice m ε τ Q) (G := fun ε => jet m ε τ Q)
    (hU.mul_left 6) hi (fun k t => jet_at m _ _ t Q k) ?_
  intro k t hh
  have hc : covariance m (L⁻¹ * Real.exp (-t)) k ∈ Icc (0:ℝ) 1 := spectrum_range _ _
  dsimp only [jet]
  rw [abs_mul,abs_of_nonneg (sq_nonneg (cutoffGreenSymbol τ (matrixSymbol Q k)))]
  refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hg k).1 (hg k).2)).trans ?_
  rw [abs_mul,abs_of_nonneg (by linarith only [hc.1] : 0 ≤ 2*(2*covariance m
    (L⁻¹ * Real.exp (-t)) k+1))]
  exact mul_le_mul (by linarith only [hc.2]) (hb k t hh) (abs_nonneg _) (by norm_num)

end Critical.TwoLoop.Return

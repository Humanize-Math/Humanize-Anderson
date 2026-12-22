import Critical.LoopJetLog
import Critical.LoopJetCost

/-! Initial data for the physical Wick contractions. The derivatives
are taken with respect to the logarithmic cutoff at fixed heat time. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes

def sumI (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) :=
  ∑' k, first m ε τ Q k

def jetI (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) :=
  ∑' k, firstJet m ε τ Q k

structure InitialSeries (m : UnitTorusMollifier) (ε ℓ : ℝ) (Q : KineticMatrix) (D C : ℝ) : Prop where
  mass : HasSum (first m ε ((ε*ℓ)^2) Q) (sumI m ε ((ε*ℓ)^2) Q)
  variance : HasSum (lattice m ε ((ε*ℓ)^2) Q) (sumZ m ε ((ε*ℓ)^2) Q)
  massJet : HasSum (firstJet m ε ((ε*ℓ)^2) Q) (jetI m ε ((ε*ℓ)^2) Q)
  varianceJet : HasSum (jet m ε ((ε*ℓ)^2) Q) (jetSum m ε ((ε*ℓ)^2) Q)
  massDeriv : HasDerivAt (fun h => sumI m (ε * Real.exp (-h)) ((ε*ℓ)^2) Q)
    (jetI m ε ((ε*ℓ)^2) Q) 0
  varianceDeriv : HasDerivAt (fun h => sumZ m (ε * Real.exp (-h)) ((ε*ℓ)^2) Q)
    (jetSum m ε ((ε*ℓ)^2) Q) 0
  I : |sumI m ε ((ε*ℓ)^2) Q| ≤ C/ε^2
  I' : |jetI m ε ((ε*ℓ)^2) Q| ≤ C/ε^2
  B : |sumZ m ε ((ε*ℓ)^2) Q| ≤ C*(1+Real.log ℓ)
  B' : |jetSum m ε ((ε*ℓ)^2) Q-D| ≤ C * (1/ℓ^2+ε)

private theorem abs_estimate {ι : Type} {f : ι → ℝ} (h : Summable f) : |∑' k, f k| ≤ ∑' k, |f k| := by
  rw [abs_le]
  exact ⟨hasSum_le (fun k => neg_abs_le _) h.abs.hasSum.neg h.hasSum,
    hasSum_le (fun k => le_abs_self _) h.hasSum h.abs.hasSum⟩

theorem initial_series_unit :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {L ℓ D : ℝ} {Q G : KineticMatrix},
      N ≤ L → 1 ≤ ℓ → ℓ^6 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ → InitialSeries m L⁻¹ ℓ Q D C := by
  obtain ⟨A,hA,h⟩ := first_control m
  obtain ⟨B,hB,hb⟩ := first_jet_cost m
  obtain ⟨U,hU,hu⟩ := log_uniform m
  obtain ⟨V,hV,hv⟩ := jet_uniform m
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((hb.and hu).and (series_derivative m))
  let C := A+B+U+V
  have hc : 0 < C := by unfold C;positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (4*m.radius),
    eventually_ge_atTop R,hv] with N hn hx hr hjet
  intro L ℓ D Q G hL ht he hQ hG hD h₁ h₂
  have hl : 0 < L := by linarith only [hn,hL]
  have hw := zero_lt_one.trans_le ht
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hq : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  have hQ' : matrixCube Q (1/8) := fun i j => (hQ i j).trans hq
  have hz : ℓ^2 ≤ L := (pow_le_pow_right₀ ht (by decide : 2 ≤ 6)).trans
    (he.trans ((show Real.sqrt N ≤ N by nlinarith only [Real.sq_sqrt (show 0 ≤ N by linarith only [hn]),hs]).trans hL))
  have hy : 2*ℓ^2 ≤ L^2 := by nlinarith only [hn,hL,hz]
  have hp : 0 < (L⁻¹*ℓ)^2 := by positivity
  have ht' : (L⁻¹*ℓ)^2 ≤ 1 := by
    rw [mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    linarith only [hy,sq_nonneg ℓ]
  obtain ⟨⟨hb',hu'⟩,hd⟩ := hR L (hr.trans hL)
  obtain ⟨hm,hc'⟩ := h (by linarith only [hn,hL]) (hx.trans hL) hp ht' hQ'
  obtain ⟨hm',hf⟩ := hb' hp ht' hQ'
  obtain ⟨hj,hj'⟩ := hjet hL ht he hQ hG hD h₁ h₂
  obtain ⟨ha,ha'⟩ := hu' ht hy hQ'
  have hg := hd hp ht' hQ'
  refine ⟨hm.hasSum,ha,hm'.hasSum,hj,hg.1,hg.2,?_,?_,?_,?_⟩
  · rw [sumI,abs_of_nonneg (tsum_nonneg (first_nn m hp hQ' _)),inv_pow,div_inv_eq_mul]
    exact hc'.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [hA,hB,hU,hV]) (sq_nonneg _))
  · rw [jetI,inv_pow,div_inv_eq_mul]
    exact ((abs_estimate hm').trans hf).trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [hA,hB,hU,hV]) (sq_nonneg _))
  · exact ha'.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [hA,hB,hU,hV])
      (add_nonneg zero_le_one (Real.log_nonneg ht)))
  exact hj'.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [hA,hB,hU,hV]) (by positivity))

theorem initial_series :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {M ℓ D : ℝ} {Q G : KineticMatrix},
      N ≤ M → 1 ≤ ℓ → ℓ^6 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ →
      InitialSeries m (Real.exp (-M)) ℓ Q D C := by
  obtain ⟨C,hC,h⟩ := initial_series_unit m
  refine ⟨C,hC,h.mono ?_⟩
  intro N hn M ℓ D Q G hm
  rw [Real.exp_neg]
  exact hn (show N ≤ Real.exp M by linarith only [hm,Real.add_one_le_exp M])

end Critical.TwoLoop.Return

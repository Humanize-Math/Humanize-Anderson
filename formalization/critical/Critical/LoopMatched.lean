import Critical.LoopScaleUniform
import Critical.LoopDeviation

/-! Initial kinetic test and its infinitesimal dilation.
The Green multiplier stays fixed during differentiation. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)

structure Matched (ε τ ℓ : ℝ) (Q : KineticMatrix) (d : I) (B : ℝ) : Prop where
  value : HasSum (fun k => green Q τ k d * covariance m ε k) (read m ε τ Q d)
  jet : HasSum (fun k => green Q τ k d * change m ε k) (readJet m ε τ Q d)
  deriv : HasDerivAt (fun h => read m (ε * Real.exp (-h)) τ Q d) (readJet m ε τ Q d) 0
  size : |read m ε τ Q d| ≤ B * ℓ^4
  speed : |readJet m ε τ Q d| ≤ B/ℓ^2

theorem matched :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {M ℓ : ℝ} {Q : KineticMatrix} {d : I}, N ≤ M → 1 ≤ ℓ → ℓ^8 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → Short d →
      Matched m (Real.exp (-M)) ((Real.exp (-M)*ℓ)^2) ℓ Q d B := by
  obtain ⟨B,hB,h⟩ := uniform_jet m
  obtain ⟨C,hC,hc⟩ := covariance_bound m
  obtain ⟨_,_,hi⟩ := change_cost m
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hi.and (readJet_deriv m))
  refine ⟨B+8192*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop R,
    eventually_ge_atTop (4*m.radius),h] with N hn hr hx hz
  intro M ℓ Q d hm ht hu hQ hd
  let L := Real.exp M
  have hL : 0 < L := Real.exp_pos _
  have hl : N ≤ L := hm.trans (by unfold L;linarith only [Real.add_one_le_exp M])
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have he : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans he
  obtain ⟨⟨hsum,_⟩,hjet⟩ := hR L (hr.trans hl)
  obtain ⟨hf,hc'⟩ := hc (by linarith only [hl,hn]) (hx.trans hl)
  have hy := weighted hf (covariance_nn m L⁻¹) hc'
    (fun k => wide_green (sq_nonneg (L⁻¹*ℓ)) hh k hd)
  rw [Real.exp_neg]
  refine ⟨hy.1.hasSum,readJet_sum m (sq_nonneg _) hh hd hsum,
    hjet (sq_nonneg _) hh hd,hy.2.trans ?_,(hz hl ht hu hQ hd).trans ?_⟩
  · rw [mul_pow,mul_comm (8192:ℝ),scale_green hL]
    linarith only [mul_nonneg hB.le (show 0 ≤ ℓ^4 by positivity)]
  · exact div_le_div_of_nonneg_right (by linarith only [hC]) (sq_nonneg _)


end Critical.TwoLoop.Return.Difference

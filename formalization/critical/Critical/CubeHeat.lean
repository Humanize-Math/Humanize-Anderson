import Critical.CubeBand

/-! The finite-dimensional space is unchanged by restoring the
physical heat cutoff. The entire cost of the missing tail is paid in
the Hilbert–Schmidt norm. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {T A A' : UnitTorusOperator} {r D D' : ℝ}

theorem restore (h : Approx (T*A) r D) (hT : ‖T‖ ≤ 1) (he : ColumnBound basis (A-A') D') :
    Nonempty (Approx (T*A') r (2*D+2*D')) := by
  letI := h.finite
  refine ⟨{ S := h.S, rank := h.rank, K := h.K, range := h.range, error := ?_ }⟩
  have hc := sub h.error (he.left hT)
  rwa [mul_sub,show T*A-h.K-(T*A-T*A') = T*A'-h.K by abel] at hc

def cost (B H n σ : ℝ) :=
  2*(256*1^2*Real.exp (-(n^2))*(B/σ^2)) +
    2*((4*Real.exp (-(n^2)/3200))^2*(H/(2*σ)^2))

theorem heat :
    ∃ B H : ℝ, 0 ≤ B ∧ 0 ≤ H ∧
      ∀ {w n : ℝ}, 0 < w → 0 < n → ∀ {σ : ℝ} (hσ : 0 < σ),
        σ = w^2/n^2 → 2*σ ≤ 1 →
        ∀ {χ : UnitTorus × UnitTorus → ℝ} (hm : Measurable χ)
          (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1),
          (∀ x y, dist x y ≤ w/20 → χ (x,y) = 1) →
          let Φ := Screen.CutHeat.operator hσ hm hc
          ColumnBound basis Φ (H/σ^2) ∧
            ∀ {R u : ℝ} {T : UnitTorusOperator} {z : UnitTorus},
              Restricts T z R → 0 ≤ u → R^2*n^2 ≤ u^2*σ →
              Nonempty (Approx (T*Φ) ((degree u (n^2):ℝ)^4) (cost B H n σ)) := by
  obtain ⟨B,hB,h⟩ := spectral
  obtain ⟨H,hH,hh⟩ := heat_bound
  refine ⟨B,H,hB,hH,?_⟩
  intro w n hw hn σ hσ ht hs χ hm hc hi Φ
  have h₁ : σ ≤ 1 := by linarith only [hs,hσ]
  constructor
  · intro s
    refine le_trans ?_ (hh hσ h₁)
    simpa only [basis,torusOperatorFourierBasis_apply,Φ] using Screen.CutHeat.hs hσ hm hc s
  intro R u T z hp hu hr
  obtain ⟨e⟩ := h hp (heat_decay hσ) zero_le_one hσ h₁ (sq_nonneg _) hu hr
  refine restore e hp.norm ?_
  have htail := cutting hσ (div_pos hw (by norm_num : (0:ℝ) < 20)) hm hc hi
  rw [show -((w/20)^2)/(8*σ) = -(n^2)/3200 by rw [ht]; field_simp; ring] at htail
  intro s
  exact (htail s).trans (mul_le_mul_of_nonneg_left (hh (by positivity) hs) (sq_nonneg _))

end Critical.Cube

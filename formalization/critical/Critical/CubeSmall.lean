import Critical.CubeHeat
import Critical.CubeMargin
import Critical.CubeCell

/-! Small cubes measured in physical coordinates. The rank bound
is n²⁴ for all multipliers supported in a cube of radius C n³ w.
None of the choices of subspace involve the displacement parameter. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {T A : UnitTorusOperator} {r r' D D' : ℝ}

theorem Approx.weaken (h : Approx T r D) (hr : r ≤ r') (hd : D ≤ D') :
    Nonempty (Approx T r' D') := by
  letI := h.finite
  exact ⟨{ S := h.S, rank := h.rank.trans hr, K := h.K, range := h.range, error := fun s => (h.error s).trans hd }⟩

theorem Trace.weaken (h : Trace T r D) (hr : r ≤ r') (hd : D ≤ D') :
    Nonempty (Trace T r' D') := by
  letI := h.finite
  exact ⟨{ S := h.S, rank := h.rank.trans hr, K := h.K, range := h.range, error := h.error.mono hd le_rfl }⟩

private theorem scale_square {n w C R : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (hr : R ≤ C*n^3*w) :
    R^2*n^2 ≤ (C*n^5)^2*(w^2/n^2) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hr 2) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem insertion_rank (C M K : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
    ∀ {σ : ℝ} (hσ : 0 < σ), σ = w^2/n^2 →
      ∀ {χ : UnitTorus × UnitTorus → ℝ} (hm : Measurable χ)
        (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1),
        (∀ x y, dist x y ≤ w/20 → χ (x,y) = 1) →
        let Φ := Screen.CutHeat.operator hσ hm hc
        ∀ {R : ℝ} {T : UnitTorusOperator} {z : UnitTorus},
          Restricts T z R → 0 ≤ R → R ≤ C*n^3*w →
          Nonempty (Trace ((M/w^2) • (Φ.adjoint * (T*Φ))) (n^24) (Real.exp (-K*n))) := by
  obtain ⟨B,H,hB,hH,h⟩ := heat
  filter_upwards [eventually_ge_atTop (2:ℝ),margin B H M K hB hH hM,degree_bound_eventually C hC]
    with n hn he hr
  intro w hl hu σ hσ ht χ hm hc hi Φ R T z hT hR hw'
  have hw := (Real.exp_pos _).trans_le hl
  have hn' : 0 < n := by linarith only [hn]
  have h₁ : 2*σ ≤ 1 := by
    rw [ht,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ hw.le hu 2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 2]
  obtain ⟨hb,hp⟩ := h hw hn' hσ ht h₁ hm hc hi
  obtain ⟨e⟩ := hp (u := C*n^5) hT (by positivity) (by rw [ht]; exact scale_square hn' hR hw')
  obtain ⟨v⟩ := trace e hb (Real.exp_pos (-(n^2)/6400))
  obtain ⟨q⟩ := v.smul (div_nonneg hM (sq_nonneg w))
  refine q.weaken hr ?_
  rw [ht]
  exact he w hl hu

end Critical.Cube

import FixedMass.RareOriginCellControl

/-! The selected anchor values and cell oscillation exclusions imply
local uniform convergence on each centered closed ball. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem eventually_uniform_rareOrigin_of_cell_bounds
    (d η : ℕ → ℝ) (hd : ∀ j, 0 < d j)
    (hdLim : Tendsto d atTop (𝓝 0)) (hηLim : Tendsto η atTop (𝓝 0))
    (F : ℕ → Coordinates 4 → ℝ) (f : Coordinates 4 → ℝ) (C : ℝ)
    (hAnchor : ∀ j (k : Grid 4), Tendsto (fun n => F n (gridPoint (d j) k)) atTop
      (𝓝 (f (gridPoint (d j) k))))
    (hOsc : ∀ j (k : Grid 4), ∀ᶠ n in atTop, ∀ z ∈ noiseCell4 (gridPoint (d j) k) (d j),
      |F n z-F n (gridPoint (d j) k)| ≤ η j)
    (hf : ∀ j (k : Grid 4) z, z ∈ noiseCell4 (gridPoint (d j) k) (d j) →
      |f z-f (gridPoint (d j) k)| ≤ C*d j) :
    ∀ R (e : ℝ), 0 < e → ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : Coordinates 4) R,
      |F n z-f z| < e := by
  intro R e he
  have hL : Tendsto (fun j => η j+C*d j) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hηLim.add (hdLim.const_mul C)
  obtain ⟨j,hj⟩ := (hL.eventually (gt_mem_nhds (half_pos he))).exists
  let b : ℤ := ⌈(R+d j)/(d j)⌉
  let S : Finset (Grid 4) := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-b) b)
  have hS (z : Coordinates 4) (hz : z ∈ Metric.closedBall 0 R) (k : Grid 4)
      (hk : z ∈ noiseCell4 (gridPoint (d j) k) (d j)) : k ∈ S := by
    let c := gridPoint (d j) k
    have hCell : z ∈ rareOriginClosedCell c (d j) :=
      ⟨fun i => (hk i (mem_univ i)).1,fun i => (hk i (mem_univ i)).2.le⟩
    have hDist : dist z c ≤ d j := rareOriginClosedCell_dist_anchor (hd j).le hCell
    have hBound : ‖c‖ ≤ R+d j := by
      have h := (dist_triangle c z 0).trans (add_le_add
        ((dist_comm c z).trans_le hDist) (Metric.mem_closedBall.mp hz))
      rwa [dist_zero_right,add_comm] at h
    apply Fintype.mem_piFinset.mpr
    intro i
    have hAbs : |(k i : ℝ)| ≤ (R+d j)/(d j) := by
      have h := (norm_le_pi_norm c i).trans hBound
      change ‖d j*(k i : ℝ)‖ ≤ R+d j at h
      rw [norm_mul,Real.norm_of_nonneg (hd j).le,Real.norm_eq_abs] at h
      exact (le_div_iff₀ (hd j)).mpr (by rwa [mul_comm])
    have hK : |k i| ≤ b := by
      exact_mod_cast hAbs.trans (Int.le_ceil ((R+d j)/(d j)))
    exact Finset.mem_Icc.mpr (abs_le.mp hK)
  have hNear (k : Grid 4) : ∀ᶠ n in atTop,
    |F n (gridPoint (d j) k)-f (gridPoint (d j) k)| < e/2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hAnchor j k)) _ (half_pos he)
  have hAll : ∀ᶠ n in atTop, ∀ k ∈ S, (|F n (gridPoint (d j) k)-f (gridPoint (d j) k)| < e/2) ∧
      ∀ z ∈ noiseCell4 (gridPoint (d j) k) (d j), |F n z-F n (gridPoint (d j) k)| ≤ η j :=
    (eventually_all_finite S.finite_toSet).2 (fun k _ => (hNear k).and (hOsc j k))
  filter_upwards [hAll] with n hn z hz
  obtain ⟨k,hk⟩ := exists_mem_noiseCell4 (hd j) z
  obtain ⟨h₁,h₂⟩ := hn k (hS z hz k hk)
  let c := gridPoint (d j) k
  have h₃ : |f c-f z| ≤ C*d j := by rw [abs_sub_comm]; exact hf j k z hk
  have h₄ : |F n z-f z| ≤ |F n z-F n c|+|F n c-f c|+|f c-f z| := by
    rw [show F n z-f z = (F n z-F n c)+(F n c-f c)+(f c-f z) by ring]
    exact (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
  exact h₄.trans_lt (by linarith only [h₁,h₂ z hk,h₃,hj])

end FixedMass

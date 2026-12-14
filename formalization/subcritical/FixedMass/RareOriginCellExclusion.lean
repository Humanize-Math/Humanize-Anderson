import FixedMass.RareOriginCellControl
import FixedMass.RareOriginTestSpatial

/-! At any prescribed exponential rate, sufficiently small fixed
cells suppress oscillations of the coupled bounded-zoom field. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareOrigin_cell_exclusion {Ω : Type*} [MeasurableSpace Ω]
    (φ : UnitTorusMollifier) (P : ℕ → Measure Ω)
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε r : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    {strength a d C η b : ℝ} (hstrength : 0 < strength) (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a)
    (hC : 0 < C) (hη : 0 < η) (hRaise : b < (η/(66*(3*C*d)*strength))^2)
    (haScale : ∀ᶠ n in atTop, a ≤ ε n/r n)
    (hLip : ∀ {s : ℝ} (hs : a ≤ s) (x y : Coordinates 4), dist x y ≤ 3*a →
      ‖rareOriginNoiseTest φ (ha.trans_le hs) x-rareOriginNoiseTest φ (ha.trans_le hs) y‖ ≤ C*dist x y)
    (x : Coordinates 4)
    (hMargin : ∀ᶠ n in atTop, ∀ z ∈ rareOriginClosedCell x d,
      ‖z‖+(ε n/r n)*φ.radius < ((1 : ℝ)/r n)/2) :
    ∀ᶠ n in atTop, P n {ω | ∃ z ∈ noiseCell4 x d, η <
      |rareOriginNoiseValue φ (W n) strength (ε n) (r n) z ω-
        rareOriginNoiseValue φ (W n) strength (ε n) (r n) x ω|} ≤
      ENNReal.ofReal (Real.exp (-b*logCutoff (ε n))) := by
  let S := 3*C*d
  have hS : 0 < S := by dsimp [S]; positivity
  let k := η/(66*S*strength)
  have hk : 0 < k := by dsimp [k]; positivity
  have hDelta : 0 < k^2-b := sub_pos.mpr hRaise
  have hGrow : ∀ᶠ n in atTop, 1/k^2 ≤ logCutoff (ε n) :=
    (tendsto_atTop.1 hLog) _
  have hExp : ∀ᶠ n in atTop, Real.log 1026/(k^2-b) ≤ logCutoff (ε n) :=
    (tendsto_atTop.1 hLog) _
  filter_upwards [hGrow,hExp,haScale,hMargin] with n hn₁ hn₂ hn₃ hn₄
  let l := logCutoff (ε n)
  have hl : 0 < l := logCutoff_pos (hε₀ n) (hε₁ n)
  let t := k*Real.sqrt l
  have ht₀ : 0 ≤ t := mul_nonneg hk.le (Real.sqrt_nonneg _)
  have htEq : t^2 = k^2*l := by dsimp [t]; rw [mul_pow,Real.sq_sqrt hl.le]
  have ht : 1 ≤ t := by
    have hSq : (1 : ℝ) ≤ t^2 := by
      rw [htEq,mul_comm]
      exact (div_le_iff₀ (sq_pos_of_pos hk)).mp hn₁
    exact le_of_not_gt fun h => (not_lt_of_ge hSq) (by
      have h' := pow_lt_pow_left₀ h ht₀ (by decide : (2 : ℕ) ≠ 0)
      rwa [one_pow] at h')
  letI : Fact (0 < (1 : ℝ)/r n) := ⟨div_pos zero_lt_one (hr₀ n)⟩
  have hInc (z : Coordinates 4) (hz : z ∈ rareOriginClosedCell x d)
      (w : Coordinates 4) (hw : w ∈ rareOriginClosedCell x d) :
      ‖rareOriginNoiseTest φ (div_pos (hε₀ n) (hr₀ n)) z-
        rareOriginNoiseTest φ (div_pos (hε₀ n) (hr₀ n)) w‖ ≤ (S/(3*d))*dist z w := by
    have hDist : dist z w ≤ 3*a := by
      have h := (dist_triangle z x w).trans (add_le_add (rareOriginClosedCell_dist_anchor hd.le hz)
        ((dist_comm x w).trans_le (rareOriginClosedCell_dist_anchor hd.le hw)))
      exact h.trans (by linarith only [hda,ha])
    rw [show S/(3*d) = C by dsimp [S]; field_simp [hd.ne']; ring]
    exact hLip hn₃ z w hDist
  have hTail := rareOrigin_cell_oscillation_tail φ (W n) (hr₀ n) (hr₁ n) (hε₀ n)
    x hd hS ht hn₄ hInc
  have hg : 0 < coupling strength (ε n) := div_pos hstrength (Real.sqrt_pos.mpr hl)
  have hThreshold : η = coupling strength (ε n)*(66*S*t) := by
    change η = (strength/Real.sqrt l)*(66*S*(k*Real.sqrt l))
    dsimp [k]
    field_simp [hS.ne',hstrength.ne',Real.sqrt_ne_zero'.mpr hl]
    ring
  refine (measure_mono (fun ω hω => ?_)).trans (hTail.trans ?_)
  · obtain ⟨z,hz,hz'⟩ := hω
    refine ⟨z,hz,?_⟩
    change η < |coupling strength (ε n)*rareOriginNoiseUncoupled φ (W n) (ε n) (r n) z ω-
      coupling strength (ε n)*rareOriginNoiseUncoupled φ (W n) (ε n) (r n) x ω| at hz'
    rw [hThreshold,← mul_sub,abs_mul,abs_of_pos hg] at hz'
    exact lt_of_mul_lt_mul_left hz' hg.le
  · apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1026),← Real.exp_add,Real.exp_le_exp,htEq]
    have h := (div_le_iff₀ hDelta).mp hn₂
    change Real.log 1026 + -(k^2*l) ≤ -b*l
    nlinarith only [h]

end FixedMass

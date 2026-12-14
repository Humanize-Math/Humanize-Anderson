import FixedMass.RareOriginCellExclusion
import FixedMass.RareOriginProfileSelection
import FixedMass.RareOriginUniformPassage

/-! A selected bounded-zoom rare realization has the actual mollified
limit profile and converges locally uniformly to it on the growing chart. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

theorem tendsto_rareOrigin_zoom (ε r : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hr₀ : ∀ n, 0 < r n)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n => ε n/r n) atTop (𝓝 s)) :
    Tendsto (fun n => (1 : ℝ)/r n) atTop atTop := by
  have hInv : Tendsto (fun n => (1 : ℝ)/ε n) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hLog).congr' (.of_forall fun n => by
      change Real.exp (Real.log (1/ε n)) = 1/ε n
      exact Real.exp_log (one_div_pos.mpr (hε₀ n)))
  refine tendsto_atTop_mono' atTop ?_ (hInv.const_mul_atTop (half_pos hs))
  filter_upwards [hScale.eventually (lt_mem_nhds (half_lt_self hs))] with n hn
  have h := mul_le_mul_of_nonneg_right hn.le (one_div_nonneg.mpr (hε₀ n).le)
  convert h using 1
  field_simp [(hε₀ n).ne',(hr₀ n).ne']

theorem rareOrigin_uniform_profile_selection {Ω : Type*} [MeasurableSpace Ω]
    (φ : UnitTorusMollifier) (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε r : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    (hZoom : Tendsto (fun n => (1 : ℝ)/r n) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n => ε n/r n) atTop (𝓝 s))
    {strength cost : ℝ} (hstrength : 0 < strength) (hCost : 0 ≤ cost)
    (A : ℕ → Set Ω)
    (hA : ∀ a > cost, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a*logCutoff (ε n))) ≤ P n (A n)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Ω) (h : Coordinates 4 → ℝ), StrictMono ρ ∧
      (∀ n, ω n ∈ A (ρ n)) ∧ MemLp h 2 volume ∧ (∫ x, (h x)^2) ≤ 2*cost*strength^2 ∧
      ∀ R (e : ℝ), 0 < e → ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : Coordinates 4) R,
        |rareOriginNoiseValue φ (W (ρ n)) strength (ε (ρ n)) (r (ρ n)) z (ω n)-h z| < e := by
  let a := s/2
  have ha : 0 < a := half_pos hs
  have haScale : ∀ᶠ n in atTop, a ≤ ε n/r n :=
    (hScale.eventually (lt_mem_nhds (half_lt_self hs))).mono fun _ hn => hn.le
  obtain ⟨C,hC,hInc⟩ := exists_rareOriginNoiseTest_uniform_increment φ ha
  let η (j : ℕ) : ℝ := ((j : ℝ)+1)⁻¹
  have hη (j : ℕ) : 0 < η j := inv_pos.mpr (by positivity)
  let q := 198*C*strength*(cost+2)
  have hq : 0 < q := by dsimp [q]; positivity
  let d (j : ℕ) := min a (η j/q)
  have hd (j : ℕ) : 0 < d j := lt_min ha (div_pos (hη j) hq)
  have hda (j : ℕ) : d j ≤ a := min_le_left _ _
  have hηLim : Tendsto η atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  have hdLim : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun j => (hd j).le) (.of_forall fun j => min_le_right _ _) ?_
    simpa only [zero_div] using hηLim.div_const q
  have hRaise (j : ℕ) : cost+1 < (η j/(66*(3*C*d j)*strength))^2 := by
    have h := (le_div_iff₀ hq).mp (min_le_right a (η j/q))
    have h' : (cost+2)*(66*(3*C*d j)*strength) ≤ η j := by
      convert h using 1
      dsimp [q]
      ring
    have h'' := (le_div_iff₀ (show 0 < 66*(3*C*d j)*strength by positivity)).mpr h'
    exact (by nlinarith only [hCost,sq_nonneg cost] : cost+1 < (cost+2)^2).trans_le
      (pow_le_pow_left₀ (by positivity : 0 ≤ cost+2) h'' 2)
  have hMargin (j : ℕ) (x : Coordinates 4) : ∀ᶠ n in atTop, ∀ z ∈ rareOriginClosedCell x (d j),
      ‖z‖+(ε n/r n)*φ.radius < ((1 : ℝ)/r n)/2 := by
    have hN := (tendsto_atTop.1 hZoom) (2*(‖x‖+d j+(s+1)*φ.radius)+1)
    filter_upwards [hN,hScale.eventually (gt_mem_nhds (lt_add_one s))] with n hn hn' z hz
    have hz' : ‖z‖ ≤ ‖x‖+d j := by
      have h := (dist_triangle z x 0).trans (add_le_add (rareOriginClosedCell_dist_anchor (hd j).le hz) le_rfl)
      simpa only [dist_zero_right,add_comm] using h
    linarith only [hn,hz',mul_le_mul_of_nonneg_right hn'.le φ.radius_nonneg]
  obtain ⟨index,hIndex⟩ := exists_surjective_nat (ℕ × Grid 4)
  let x (i : ℕ) := gridPoint (d (index i).1) (index i).2
  let bad (i n : ℕ) : Set Ω := {ω | ∃ z ∈ noiseCell4 (x i) (d (index i).1),
    η (index i).1 < |rareOriginNoiseValue φ (W n) strength (ε n) (r n) z ω-
      rareOriginNoiseValue φ (W n) strength (ε n) (r n) (x i) ω|}
  have hFar (i : ℕ) : ∀ᶠ n in atTop, ‖x i‖+(ε n/r n)*φ.radius < ((1 : ℝ)/r n)/2 :=
    (hMargin (index i).1 (x i)).mono fun _ hn =>
      hn (x i) ⟨le_rfl,fun _ => le_add_of_nonneg_right (hd _).le⟩
  have hBad (i : ℕ) : ∃ b > cost, ∀ᶠ n in atTop, P n (bad i n) ≤
      ENNReal.ofReal (Real.exp (-b*logCutoff (ε n))) :=
    ⟨cost+1,lt_add_one _,rareOrigin_cell_exclusion φ P W ε r hε₀ hε₁ hr₀ hr₁ hLog hstrength
      ha (hd _) (hda _) hC (hη _) (hRaise _) haScale hInc (x i) (hMargin _ (x i))⟩
  obtain ⟨ρ,ω,u,hρ,hω,hu,hAnchor,hAvoid⟩ := rareOrigin_profile_selection_of_exclusions φ P W ε r
    hε₀ hε₁ hr₀ hr₁ hLog hs hScale x hFar strength hCost A hA bad hBad
  let h := rareMollifiedOriginProfile φ s u
  obtain ⟨hLp,hCost'⟩ := rareMollifiedOriginProfile_cost φ hs u
  have hNorm := (pow_le_pow_left₀ (norm_nonneg u) hu 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hCost) (sq_nonneg strength)))
  refine ⟨ρ,ω,h,hρ,hω,hLp,hCost'.trans hNorm,?_⟩
  let F (n : ℕ) (z : Coordinates 4) := rareOriginNoiseValue φ (W (ρ n)) strength (ε (ρ n)) (r (ρ n)) z (ω n)
  have hAnchor' (j : ℕ) (k : Grid 4) : Tendsto (fun n => F n (gridPoint (d j) k)) atTop
      (𝓝 (h (gridPoint (d j) k))) := by
    obtain ⟨i,hi⟩ := hIndex (j,k)
    simpa only [x,hi,F,h] using hAnchor i
  have hOsc (j : ℕ) (k : Grid 4) : ∀ᶠ n in atTop, ∀ z ∈ noiseCell4 (gridPoint (d j) k) (d j),
      |F n z-F n (gridPoint (d j) k)| ≤ η j := by
    obtain ⟨i,hi⟩ := hIndex (j,k)
    refine (hAvoid i).mono fun n hn z hz => le_of_not_gt fun hrs => hn ?_
    refine ⟨z,?_,?_⟩
    · simpa only [x,hi] using hz
    · simpa only [x,hi,F] using hrs
  have hf (j : ℕ) (k : Grid 4) (z : Coordinates 4) (hz : z ∈ noiseCell4 (gridPoint (d j) k) (d j)) :
      |h z-h (gridPoint (d j) k)| ≤ (C*‖u‖)*d j := by
    let c := gridPoint (d j) k
    have hCell : z ∈ rareOriginClosedCell c (d j) :=
      ⟨fun i => (hz i (mem_univ i)).1,fun i => (hz i (mem_univ i)).2.le⟩
    have hDist : dist z c ≤ d j := rareOriginClosedCell_dist_anchor (hd j).le hCell
    have hSmall := hDist.trans ((hda j).trans (by linarith only [ha] : a ≤ 3*a))
    change |rareMollifiedOriginProfile φ s u z-rareMollifiedOriginProfile φ s u c| ≤ _
    rw [← rareOriginNoiseTest_inner φ hs z u,← rareOriginNoiseTest_inner φ hs c u,← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hL := hInc (show a ≤ s from (half_lt_self hs).le) z c hSmall
    exact ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDist hC.le) (norm_nonneg _))).trans_eq (by ring)
  exact eventually_uniform_rareOrigin_of_cell_bounds d η hd hdLim hηLim F h (C*‖u‖) hAnchor' hOsc hf

end FixedMass

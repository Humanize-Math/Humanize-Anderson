import FixedMass.RareIndependentCellCount
import FixedMass.PhysicalOrdinaryRareWindow
import Mathlib.Data.Nat.Choose.Bounds

/-! Fixed zoomed windows have a uniform number of occupied screening
cells outside an admissible exponential exceptional event. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem eventually_rare_cell_exponential_budget {d J : ℝ} {K : ℕ}
    (hK : J < (K:ℝ)*d) (C : ℕ) :
    ∀ᶠ L : ℝ in atTop, (C:ℝ≥0∞)*(ENNReal.ofReal (Real.exp (-(d*L))))^K ≤
      ENNReal.ofReal (Real.exp (-(J*L))) := by
  let D := max 1 (C:ℝ)
  have hD₀ : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hD : (C:ℝ) ≤ D := le_max_right _ _
  let p := (K:ℝ)*d-J
  have hp : 0 < p := sub_pos.mpr hK
  filter_upwards [eventually_ge_atTop (Real.log D/p)] with L hL
  have h : Real.log D ≤ p*L := by
    have h := (div_le_iff₀ hp).1 hL
    simpa only [mul_comm] using h
  have he : (C:ℝ) ≤ Real.exp (p*L) := hD.trans
    ((Real.exp_log hD₀).symm.le.trans (Real.exp_le_exp.mpr h))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans_eq (by
    rw [← Real.exp_add]
    congr 1
    dsimp only [p]
    ring)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalRareMarked_cellCover
    {m B d J D : ℝ} (hm : 0 < m) (hB : 16 ≤ B) (hd : 0 < d) (hJ : 0 < J) (hD : 0 ≤ D) :
    ∃ K : ℕ, ∀ {η M : ℝ}, 0 < η → 0 ≤ M → ∀ᶠ L : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {n N : ℕ} (h : n+1 ≤ N) (q : Fin N → ScreeningRadius)
      {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r)
      (strength counterterm : ℝ) (o : UnitTorus),
      let u := q ∘ Fin.castLE h
      let Q := u (Fin.last n)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
      let U₀ := physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)
      Q.width = B*Q.radius → Q.width ≤ 8 → 0 < Q.delta → Q.radius/2 ≤ 1 → η*r ≤ Q.radius →
      2*(Q.radius+Q.inputReach+screeningScheduleInputReach (u ∘ Fin.castSucc)+ε*φ.radius) ≤ D*Q.radius →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L))) →
      ∃ E, MeasurableSet E ∧
        (∀ p ∉ E, ∃ S : Finset UnitTorus, S.card ≤ K ∧
          ∀ y ∈ Metric.closedBall o (M*r), physicalScreeningLastJump m hm U u (screeningPrefixView h p) y ≠ 0 →
            ∃ x ∈ S, y ∈ Metric.closedBall x (Q.radius/2)) ∧
        physicalScreeningProductLaw P L q E ≤ ENNReal.ofReal (Real.exp (-(J*L))) := by
  classical
  let k := ⌈4*D⌉₊
  let p := (2*k+1)^4
  let d₀ := d/2
  have hd₀ : 0 < d₀ := half_pos hd
  obtain ⟨j,hj⟩ := exists_nat_gt (J/d₀)
  have hRate : J < (j:ℝ)*d₀ := (div_lt_iff₀ hd₀).1 hj
  refine ⟨p*(j-1),?_⟩
  intro η M hη hM
  let C := (22*max (1/2) (M/η))^4
  let A := (2*(1+2*B))^4
  let a := (B/8)^4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB₀ : 0 < B := (by norm_num : (0:ℝ) < 16).trans_le hB
  have ha : 0 < a := pow_pos (div_pos hB₀ (by norm_num)) _
  have hSmallRate : d₀ < d := by dsimp only [d₀]; linarith only [hd]
  filter_upwards [eventually_physical_lastJump_exclusion_rate hA (show 0 ≤ (1:ℝ) from zero_le_one) ha hSmallRate,
    eventually_rare_cell_exponential_budget hRate (p*(⌈C⌉₊^j))] with L hCell hTotal
  intro Ω _ P _ φ W n N h q Bclamp ε r hBclamp hε hr strength counterterm o
    u Q U μ₀ U₀ hWidth hSmall hDelta hHalf hScale hReach hRare
  let R := max (Q.radius/2) (M*r)
  obtain ⟨g,S,hg,_,hgCap,hCover,hCard⟩ := exists_unitScreeningGrid_local_cover
    (half_pos Q.radius_pos) hHalf (le_max_left (Q.radius/2) _) o
  have hGrid : 2*(Q.radius+Q.inputReach+screeningScheduleInputReach (u ∘ Fin.castSucc)+ε*φ.radius) ≤
      (k:ℝ)/(g:ℝ) := by
    have hg₀ : 0 < (g:ℝ) := by exact_mod_cast hg
    apply (le_div_iff₀ hg₀).2
    have hq : (g:ℝ) ≤ 4/Q.radius := hgCap.trans_eq (by field_simp [Q.radius_pos.ne']; ring)
    have hProduct := mul_le_mul hReach hq hg₀.le (mul_nonneg hD Q.radius_pos.le)
    refine hProduct.trans ?_
    exact (show D*Q.radius*(4/Q.radius) = 4*D by field_simp [Q.radius_pos.ne']; ring).le.trans (Nat.le_ceil _)
  obtain ⟨colour,hInd⟩ := exists_colouring_indep_physicalScreeningLastJumpCellException φ W m hm hBclamp hε
    strength counterterm L u hg k Q.radius_pos.le hGrid
  let μ := physicalScreeningProductLaw P L u
  let F (i : Fin 4 → Fin g) :=
    physicalScreeningLastJumpCellException m hm U u (unitScreeningGridCentre g i) Q.radius
  have hF (i : Fin 4 → Fin g) : MeasurableSet (F i) :=
    measurableSet_physicalScreeningLastJumpCellException m hm U u _ _
  have hIndSet (l : Fin p) : iIndepSet (fun i : {i // colour i = l} ↦ F i.1) μ :=
    iIndepSet_of_iIndepFun_real_indicators _ (fun i ↦ hF i.1) (hInd l)
  have hProb (i : Fin 4 → Fin g) : μ (F i) ≤ ENNReal.ofReal (Real.exp (-(d₀*L))) := by
    refine (measure_physicalScreeningLastJumpCellException_le_of_origin φ W m hm hBclamp hB₀.le hε
      strength counterterm L u hWidth hSmall (unitScreeningGridCentre g i) _ hRare).trans ?_
    simpa only [ENNReal.ofReal_one,one_mul,A,a] using hCell
  have hRatio : R/Q.radius ≤ max (1/2) (M/η) := by
    apply (div_le_iff₀ Q.radius_pos).2
    apply max_le
    · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Q.radius_pos.le)
      ring
    · have hComp := mul_le_mul_of_nonneg_left hScale (div_nonneg hM hη.le)
      refine ((le_of_eq ?_).trans hComp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) Q.radius_pos.le)
      field_simp [hη.ne'] <;> ring
  have hCardS : S.card ≤ ⌈C⌉₊ := by
    have hBase : 11*(R/(Q.radius/2)) = 22*(R/Q.radius) := by ring
    rw [hBase] at hCard
    have hR₀ : 0 ≤ R := (half_pos Q.radius_pos).le.trans (le_max_left _ _)
    have h := hCard.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (div_nonneg hR₀ Q.radius_pos.le))
      (mul_le_mul_of_nonneg_left hRatio (by norm_num)) 4)
    exact_mod_cast (show (S.card:ℝ) ≤ (⌈C⌉₊:ℝ) from h.trans (Nat.le_ceil C))
  let E := {ω | p*(j-1)+1 ≤ rareCellCount F S ω}
  have hE : MeasurableSet E := measurableSet_rareCellCount_ge F hF S _
  have hCount : μ E ≤ ENNReal.ofReal (Real.exp (-(J*L))) := by
    have hCount := measure_rareCellCount_ge_of_coloured_indep F hF colour hIndSet S j (fun i _ ↦ hProb i)
    refine (show μ E ≤ _ from by simpa only [Fintype.card_fin] using hCount).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin p ↦ (⌈C⌉₊^j:ℕ)*(ENNReal.ofReal (Real.exp (-(d₀*L))))^j)
      (fun l _ ↦ ?_)).trans ?_
    · have hCard' : (S.subtype (fun i ↦ colour i = l)).card ≤ ⌈C⌉₊ :=
        (by rw [Finset.card_subtype]; exact Finset.card_filter_le _ _ :
          (S.subtype (fun i ↦ colour i = l)).card ≤ S.card).trans hCardS
      have hN := (Nat.choose_le_pow _ j).trans (Nat.pow_le_pow_left hCard' j)
      exact mul_le_mul_right' (by exact_mod_cast hN) _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact_mod_cast hTotal
  let view := screeningPrefixView (Ω := Ω) h
  have hView := measurePreserving_screeningPrefixView P L h q
  refine ⟨view ⁻¹' E,hE.preimage hView.measurable,?_,?_⟩
  · intro ω hω
    let active := S.filter (fun i ↦ view ω ∈ F i)
    let Cset := active.image (unitScreeningGridCentre g)
    have hAct : active.card ≤ p*(j-1) := by
      have h : view ω ∉ E := hω
      exact Nat.le_of_lt_succ (lt_of_not_ge h)
    refine ⟨Cset,Finset.card_image_le.trans hAct,?_⟩
    intro y hy hyn
    obtain ⟨i,hi,hy'⟩ := hCover y (Metric.closedBall_subset_closedBall (le_max_right _ _) hy)
    have hWidth' : Q.radius ≤ Q.width/16 := by
      rw [le_div_iff₀ (by norm_num : 0 < (16:ℝ)),hWidth,mul_comm Q.radius 16]
      exact mul_le_mul_of_nonneg_right hB Q.radius_pos.le
    have hFi : view ω ∈ F i := nonzero_physicalScreeningIncrement_mem_cellException m hm Q U₀ hDelta
      (unitScreeningGridCentre g i) hWidth' (screeningLastView (view ω))
      (Metric.closedBall_subset_closedBall (by linarith only [Q.radius_pos]) hy') hyn
    exact ⟨unitScreeningGridCentre g i,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hFi⟩),hy'⟩
  · change physicalScreeningProductLaw P L q (view ⁻¹' E) ≤ _
    rw [hView.measure_preimage hE.nullMeasurableSet]
    exact hCount

end FixedMass

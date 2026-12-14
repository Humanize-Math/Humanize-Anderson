import FixedMass.PhysicalGeometricRareScales
import FixedMass.PhysicalOrdinaryRarePrefixReadout
import FixedMass.PhysicalTerminalRareClockRange

/-! The descending rare clocks are the actual cuts of the reached
ordinary geometric schedule. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem exists_physicalOrdinary_highZoom_scales_of_reached_windows
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {m α δ a B H rate rareRate A z₁ : ℝ} (hm : 0 < m) (hα : 0 < α) (ha : 1 < a)
    (r₀ noiseReach L zFloor T : ℕ → ℝ) (hr₀ : ∀ n, 0 < r₀ n)
    (U₀ : ℕ → ScreeningPotentialSection Ω) {S : ℕ → ℕ} (q : ∀ n, Fin (S n) → ScreeningRadius)
    (hWindow : ∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (noiseReach n)
      rate rareRate A (zFloor n) z₁ (T n) (U₀ n) (q n))
    (hRatio : Tendsto (fun n ↦ (r₀ n*Real.exp (T n))/r₀ n) atTop atTop)
    (hPeriod : Tendsto (fun n ↦ (r₀ n*Real.exp (T n))⁻¹) atTop atTop) :
    ∃ (θ : ℕ → ℕ) (d : RareRayleighScales) (b : ℝ)
      (step : ℕ → ∀ n, Fin (S (θ n))), StrictMono θ ∧ b ∈ Icc a⁻¹ 1 ∧
      let r (n : ℕ) := (d.L n)⁻¹
      let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
      let cut (j n : ℕ) := S (θ n)-j
      let v (j n : ℕ) := if j=0 then T (θ n) else (cut j n:ℝ)*Real.log a
      (∀ n, r n = r₀ (θ n)*Real.exp (T (θ n))) ∧ (∀ n, d.τ 0 n = (r n)^2) ∧
      (∀ j n, ρ j n = r₀ (θ n)*Real.exp (v j n)) ∧ (∀ j n, ρ j n ≤ r n) ∧
      (∀ j n, v j n ∈ Icc ((cut j n:ℝ)*Real.log a)
        (if cut j n=S (θ n) then T (θ n) else ((cut j n+1:ℕ):ℝ)*Real.log a)) ∧
      (∀ j, b*(a⁻¹)^j ≤ d.η j ∧ d.η j ≤ (a⁻¹)^j) ∧
      (∀ j, d.η (j+1) ≤ d.η j ∧ d.η j ≤ a^2*d.η (j+1)) ∧
      (α*a^4 ≤ 1 → ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2) ∧
      (∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) ∧
      (∀ j, Tendsto (fun n ↦ (q (θ n) (step j n)).radius/r n) atTop (𝓝 (b*(a⁻¹)^j))) := by
  let R (n : ℕ) := r₀ n*Real.exp (T n)
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hexp (j : ℕ) : Real.exp ((j:ℝ)*Real.log a) = a^j := by
    rw [Real.exp_nat_mul,Real.exp_log ha₀]
  have hRad (n : ℕ) (j : Fin (S n)) : (q n j).radius = r₀ n*a^(j.val+1) := (hWindow n).stage_geometry j |>.1
  have hLower (n : ℕ) : r₀ n*a^(S n) ≤ R n := by
    rw [← hexp (S n)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hWindow n).clock_lower) (hr₀ n).le
  have hUpper (n : ℕ) : R n ≤ r₀ n*a^(S n+1) := by
    rw [← hexp (S n+1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hWindow n).clock_upper) (hr₀ n).le
  obtain ⟨θ,d,b,step,hθ,hb,hL,hτ,hρ,hLe,hGeom,hMono,hStepRatio,hAdj,hStepLim⟩ :=
    exists_physicalGeometric_rareRayleighScales ha r₀ R hr₀
      (fun n ↦ mul_pos (hr₀ n) (Real.exp_pos (T n))) hPeriod S S (fun _ ↦ le_rfl) q hRad hRatio hLower hUpper
  have hInv (n : ℕ) : (d.L n)⁻¹ = R (θ n) := by rw [hL,inv_inv]
  refine ⟨θ,d,b,step,hθ,hb,hInv,fun n ↦ (hτ n).trans (congrArg (·^2) (hInv n).symm),
    ?_,fun j n ↦ (hLe j n).trans_eq (hInv n).symm,?_,hGeom,hMono,hStepRatio hα.le,hAdj,?_⟩
  · intro j n
    by_cases hj : j=0
    · simpa only [hj,if_pos rfl] using hρ j n
    · simpa only [if_neg hj,hexp] using hρ j n
  · intro j n
    exact physicalOrdinaryRare_cutoff_in_reachedWindow ha (S (θ n)) j
      ⟨(hWindow (θ n)).clock_lower,(hWindow (θ n)).clock_upper⟩
  · intro j
    refine (hStepLim j).congr fun n ↦ ?_
    exact congrArg ((q (θ n) (step j n)).radius/·) (hInv n).symm

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_highZoom_scales_of_eventually_reached_windows
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {m α δ a B H rate rareRate A z₁ c : ℝ} (hm : 0 < m) (hα : 0 < α) (ha : 1 < a) (hc : 0 < c)
    (ε noiseReach L zFloor T : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hCutoff : Tendsto ε atTop cutoffFilter)
    (U₀ : ℕ → ScreeningPotentialSection Ω) {S : ℕ → ℕ} (q : ∀ n, Fin (S n) → ScreeningRadius) :
    let r₀ (n : ℕ) := c*ε n
    let hr₀ (n : ℕ) := mul_pos hc (hε n)
    let R (n : ℕ) := r₀ n*Real.exp (T n)
    (∀ᶠ n in atTop, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (noiseReach n)
      rate rareRate A (zFloor n) z₁ (T n) (U₀ n) (q n) ∧ R n ≤ terminalPhysicalRadius (ε n)) →
    Tendsto (fun n ↦ ε n/R n) atTop (𝓝 (0:ℝ)) →
    ∃ (θ : ℕ → ℕ) (d : RareRayleighScales) (b : ℝ)
      (step : ℕ → ∀ n, Fin (S (θ n))), StrictMono θ ∧ b ∈ Icc a⁻¹ 1 ∧
      let r (n : ℕ) := (d.L n)⁻¹
      let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
      let cut (j n : ℕ) := S (θ n)-j
      let v (j n : ℕ) := if j=0 then T (θ n) else (cut j n:ℝ)*Real.log a
      (∀ n, r n = R (θ n)) ∧ (∀ n, d.τ 0 n = (r n)^2) ∧
      (∀ j n, ρ j n = r₀ (θ n)*Real.exp (v j n)) ∧
      (∀ j n, d.τ j n = cutoffTime (r₀ (θ n)) (v j n)) ∧ (∀ j n, ρ j n ≤ r n) ∧
      (∀ j n, v j n ∈ Icc ((cut j n:ℝ)*Real.log a)
        (if cut j n=S (θ n) then T (θ n) else ((cut j n+1:ℕ):ℝ)*Real.log a)) ∧
      (∀ j, b*(a⁻¹)^j ≤ d.η j ∧ d.η j ≤ (a⁻¹)^j) ∧
      (∀ j, d.η (j+1) ≤ d.η j ∧ d.η j ≤ a^2*d.η (j+1)) ∧
      (α*a^4 ≤ 1 → ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2) ∧
      (∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) ∧
      (∀ j, Tendsto (fun n ↦ (q (θ n) (step j n)).radius/r n) atTop (𝓝 (b*(a⁻¹)^j))) ∧
      ∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ (θ n)) hα (L (θ n)) δ a B H (noiseReach (θ n))
        rate rareRate A (zFloor (θ n)) z₁ (T (θ n)) (U₀ (θ n)) (q (θ n)) := by
  intro r₀ hr₀ R hWindow hZoom
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hWindow
  let σ (n : ℕ) := s₀+n
  have hσ : StrictMono σ := fun _ _ hab ↦ Nat.add_lt_add_left hab s₀
  have hAll (n : ℕ) := hs₀ (σ n) (Nat.le_add_right _ _)
  have hR (n : ℕ) : 0 < R n := mul_pos (hr₀ n) (Real.exp_pos (T n))
  have hPeriod := tendsto_physicalTerminalShooting_inverse_radius (ε ∘ σ) (R ∘ σ)
    (hCutoff.comp hσ.tendsto_atTop) (fun n ↦ hR (σ n)) (fun n ↦ (hAll n).2)
  have hRatio := (tendsto_physicalTerminalShooting_high_ratio hc ε R hε hR hZoom).comp hσ.tendsto_atTop
  obtain ⟨θ,d,b,step,hθ,hb,hr,hτ,hρ,hLe,hTime,hGeom,hMono,hStepRatio,hAdj,hLim⟩ :=
    exists_physicalOrdinary_highZoom_scales_of_reached_windows hm hα ha (r₀ ∘ σ)
      (noiseReach ∘ σ) (L ∘ σ) (zFloor ∘ σ) (T ∘ σ) (fun n ↦ hr₀ (σ n))
      (U₀ ∘ σ) (fun n ↦ q (σ n)) (fun n ↦ (hAll n).1) hRatio hPeriod
  have hτtime (j n : ℕ) : d.τ j n = cutoffTime (r₀ (σ (θ n)))
      (if j=0 then T (σ (θ n)) else ((S (σ (θ n))-j:ℕ):ℝ)*Real.log a) := by
    refine (Real.sq_sqrt (d.hτ₀ j n).le).symm.trans ?_
    exact (congrArg (·^2) (hρ j n)).trans (cutoffTime_eq_logRadius_sq _ _).symm
  exact ⟨σ ∘ θ,d,b,step,hσ.comp hθ,hb,hr,hτ,hρ,hτtime,hLe,hTime,hGeom,hMono,hStepRatio,hAdj,hLim,
    fun n ↦ (hAll (θ n)).1⟩

end FixedMass


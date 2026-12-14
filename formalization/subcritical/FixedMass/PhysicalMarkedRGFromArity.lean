import FixedMass.PhysicalMarkedRGClockComparison
import FixedMass.PhysicalMarkedOrdinaryClockControl
import FixedMass.PhysicalMarkedMeanClockControl
import FixedMass.PhysicalMarkedMixedClockControl
import FixedMass.PhysicalMarkedRGOrders

/-! The marked response estimate from the ordinary and marked arities
on one genuine screened clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical InnerProductSpace Interval

noncomputable section
namespace FixedMass

local instance physicalMarkedRGFromArityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_physicalMarkedRG_reference_and_projected_of_arities_radius_bound {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    {m δ α G B c u₀ A strength κ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hG : 0 ≤ G) (hB : 16 ≤ B) (hc : 0 < c) (hu₀ : 0 < u₀) (hA : 1 ≤ A)
    (hStr : 0 < strength) (hκ : 0 < κ) (p : ℕ) :
    ∃ C Y L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Y ∧ 1 ≤ L₀ ∧
      ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε Bclamp L : ℝ} (hε : 0 < ε) (hCl : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (counterterm : ℝ), ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      Bclamp*u₀^2 ≤ 1/8 → |counterterm| * (u₀*ε)^2 ≤ 1/8 →
      ∀ (n : ℕ) (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time 0=0 → time n ≤ T → T ≤ L →
      ∀ Rbound : ℝ, (u₀*ε)*Real.exp T ≤ Rbound →
      let r₀ := u₀*ε
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos (mul_pos hu₀ hε) (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos (mul_pos hu₀ hε) s)
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let init := clampedScreeningInitial hCl strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm init (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm init (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let V (i : ℕ) := ordinaryEffectivePath hm r₀ (U i).operator
      let Vraw (i : ℕ) := ordinaryEffectivePath hm r₀ (raw i).operator
      let J (i : ℕ) (s : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ (U i).operator
      let a (i : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ i) (ht s) (V i s) 1‖
      let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) hT (Vraw i s) 2
      let j (i : ℕ) := physicalMarkedClockMass (μ i) (r₀ := r₀) hm (U i).operator
      let Z (i : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 2 => V i s) coarseCovarianceOrder))
      let arity (i : ℕ) (s : ℝ) := physicalArityProfile (μ i) (ht s) (V i s) (r s) 8
      let arityJ (i : ℕ) (s : ℝ) := physicalMarkedArityProfile (μ i) (ht s) (V i s) (J i s) (r s) 8
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      let g := strength*L^(-1/2:ℝ)
      let Γ := (1+Real.log L)^(2*p)
      let D := A*covarianceClockErrorRate strength (4*p) L Rbound
      g ≤ 1 → κ ≤ 1-rgCoefficient*g^2*T →
      (n:ℝ)*L⁻¹^6 ≤ g^2 → (n:ℝ)*L⁻¹^6 ≤ L^(-3:ℝ) →
      (coupling strength ε+r₀^2*|counterterm|)^2+r₀^2*|counterterm| ≤ A*g^2 → ‖j 0 0-1‖ ≤ A*g^2 →
      R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 → 2*((1+α)*r₀^2) ≤ 1 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ G*(lastStep i).radius) →
      (∀ i < n, (μ i) {w | screeningEnergy m hm (lastStep i) (raw i) w 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖b i s-(g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D ∧
        a i s ≤ A*g^2 ∧ ‖b i s‖ ≤ A*g^2 ∧ Z i s ≤ A*Γ*(g^4+g^2*Real.exp (-2*s)) ∧
        arity i s 1 ≤ ENNReal.ofReal (A*Γ*g^2) ∧ arity i s 2 ≤ ENNReal.ofReal (A*Γ*g^2) ∧
        arity i s 3 ≤ ENNReal.ofReal (A*Γ*g^4) ∧ arityJ i s 2 ≤ ENNReal.ofReal (A*Γ*g^2) ∧
        arityJ i s 3 ≤ ENNReal.ofReal (A*Γ*g^3)) →
      ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ C*markedResponseErrorRate strength (4*p) L Rbound ∧
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*cutoffTime r₀ T)
        (physicalRelativeCumulant (μ n) (ht T) (fun _ : Fin 1 => J n T) physicalMeanEndpointOrder)) ≤ Y*Γ*g^2 := by
  have hAn : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨Ccmp,Jcmp,J₀,Lcmp,hCcmp,hJcmp,hJ₀,hLcmp,hJOut,hCmp⟩ := exists_physicalMarkedRG_reference_of_defects (P := P)
    hm hδ hα hα' hG hB hc hAn 6
  obtain ⟨CY,JY,LY,hCY,hJY,hLY,hY⟩ := φ.exists_physicalMarkedMeanClock_control (P := P)
    hm hδ hδsmall hα hα' hG hB hc hu₀ 6
  obtain ⟨CE,JE,LE,hCE,hJE,hLE,hE⟩ := exists_physicalMarkedMixedDefect_clock_control (P := P)
    hm hδ hα hα' hG hB hc hAn hJ₀ 6
  obtain ⟨CH,JH,LH,hCH,hJH,hLH,hH⟩ := exists_physicalMarkedOrdinaryClock_mean_control (P := P)
    hm hδ hα hα' hG hB hc 6
  obtain ⟨_,_,Cdb,_,_,hCdb,hRead⟩ := exists_physicalMarkedOrdinaryClock_readouts hm hα hα'
  obtain ⟨Cdj,hCdj,hDj⟩ := exists_physicalMarkedClock_derivative_le_of_arity hm hα hα'
  let Cb := Cdb*(A+(2+m)*A^2)
  let Cj := Cdj*(A+2*A*J₀)
  let A' := A+(3*CY*A+JY)+Cb+Cj+J₀
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  have hCj : 0 ≤ Cj := by dsimp only [Cj]; positivity
  have hA'A : A ≤ A' := by dsimp only [A']; linarith only [hCb,hCj,hJ₀,hJY,mul_nonneg (by positivity : 0 ≤ 3*CY) hAn]
  have hA' : 1 ≤ A' := hA.trans hA'A
  have hA'n : 0 ≤ A' := zero_le_one.trans hA'
  let S := (8+m)*A'^2
  let B' := 1+CE*(S+A'*(1+J₀))+J₀*CH*(3*A'+3*A'^2)+(1+J₀)*(JE+JH)+A'*J₀
  let F := A+Jcmp+J₀+Ccmp*B'
  have hB' : 0 ≤ B' := by dsimp only [B',S]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  let C := κ^(-(1/4:ℝ))*(2*F+2*heatContractionConstant*F^2*(1+strength^2))
  have hC : 0 ≤ C := by dsimp only [C]; have := heatContractionConstant_pos.le; positivity
  let L₀ := max (max Lcmp LY) (max LE LH)
  refine ⟨C,A',L₀,hC,hA'n,hLcmp.trans ((le_max_left Lcmp LY).trans (le_max_left _ _)),?_⟩
  intro W ε Bclamp L hε hCl hL counterterm hε₁ hClear hSize hTerm n Q time hTime T hZero hT hTL Rbound hRbound
    r₀ r R hr ht hθ init U raw μ V Vraw J a b j Z arity arityJ next lastStep g Γ D
    hg₁ hMargin hDrop hDrop' hInitY hInitj hHalf hπ hTime' hInitTime hPrefix hRadius hRatio hPost hGeom hRare hOrd
  have hLcmp' := (le_max_left Lcmp LY).trans ((le_max_left _ _).trans hL)
  have hLY' := (le_max_right Lcmp LY).trans ((le_max_left _ _).trans hL)
  have hLE' := (le_max_left LE LH).trans ((le_max_right _ _).trans hL)
  have hLH' := (le_max_right LE LH).trans ((le_max_right _ _).trans hL)
  have hL₁ := hLcmp.trans hLcmp'
  have hLp : 0 ≤ L := zero_le_one.trans hL₁
  have hLog := Real.log_nonneg hL₁
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hΓ : 1 ≤ Γ := by
    dsimp only [Γ]
    exact one_le_pow₀ (by linarith only [Real.log_nonneg hL₁])
  have hΓn : 0 ≤ Γ := zero_le_one.trans hΓ
  have hΓ₂ : 1 ≤ Γ^2 := one_le_pow₀ hΓ
  have hT₀ : 0 ≤ T := (hZero ▸ hTime (Nat.zero_le n)).trans hT
  have hr₀ : 0 < r₀ := mul_pos hu₀ hε
  have hrM : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hNext (k : ℕ) (hk : k≤n) : next k ≤ T := by
    rcases hk.lt_or_eq with hk' | hk'
    · exact (if_neg hk'.ne).le.trans ((hTime (Nat.succ_le_of_lt hk')).trans hT)
    · subst k
      exact (if_pos rfl).le
  have hHalfR : R^2 ≤ 1/2 := (pow_le_pow_left₀ (hr T).le hHalf 2).trans (by norm_num)
  have hLocal (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) :=
    hRead φ W hr₀ hε hCl hδ strength counterterm L (Q i)
      ((pow_le_pow_left₀ (hr _).le (hrM (hNext i hi)) 2).trans hHalfR) (hRatio i hi) (hPost i hi) hs
  have hGap (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) (ω) :
      physicalScreeningGapAt m hm (hr s) δ ((U i).operator ω) :=
    physicalScreeningGapAt_between hm (hr (time i)) (hr s) hδ (hrM hs.1)
      ((pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans (hRatio i hi)) _ (hPost i hi ω)
  have hEq (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) :
      b i s = physicalArityFullMass (μ i) (ht s) (V i s) 2 := ((hLocal i hi s hs).2.2.2.2 hθ).2.1
  have hY' := hY W hε hCl hLY' strength counterterm hStr hε₁ hClear hSize hTerm n Q time hTime hZero hT
    (show 0 ≤ A*Γ*g^2 by positivity) (show 0 ≤ A*Γ*g^2 by positivity) (hHalf.trans (by norm_num)) hπ hTime' hInitTime
    hPrefix hRadius hRatio hPost hGeom hRare (fun i hi s hs => by
      obtain ⟨_,_,_,_,hQ₁,_,_,hJ₂,_⟩ := hOrd i hi s hs
      exact ⟨hJ₂,hQ₁⟩)
  have hY'' (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) :
      scaledCumulantNorm 0 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 1 => J i s) physicalMeanEndpointOrder)) ≤ A'*Γ*g^2 := by
    have h := hY' i hi s hs
    have hΓg : g^2 ≤ Γ*g^2 := le_mul_of_one_le_left (sq_nonneg _) hΓ
    have hJp := mul_le_mul_of_nonneg_left (hDrop.trans hΓg) hJY
    have hAo : 3*CY*A+JY ≤ A' := by dsimp only [A']; linarith only [hAn,hCb,hCj,hJ₀]
    refine h.trans ?_
    calc
      _ ≤ CY*(A*(Γ*g^2)+A*Γ*g^2+A*Γ*g^2)+JY*(Γ*g^2) := add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right
          (hInitY.trans (mul_le_mul_of_nonneg_left hΓg hAn)) _) _) hCY)
        ((show (n:ℝ)*(JY*L⁻¹^6) = JY*((n:ℝ)*L⁻¹^6) by ring).le.trans hJp)
      _ = (3*CY*A+JY)*(Γ*g^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hAo (show 0 ≤ Γ*g^2 by positivity)).trans_eq (by ring)
  have hAorder : ∀ i≤n, ∀ s ∈ Icc (time i) (next i), a i s ≤ A'*g^2 ∧ ‖b i s‖ ≤ A'*g^2 := by
    intro i hi s hs
    exact ⟨(hOrd i hi s hs).2.1.trans (mul_le_mul_of_nonneg_right hA'A (sq_nonneg _)),
      (hOrd i hi s hs).2.2.1.trans (mul_le_mul_of_nonneg_right hA'A (sq_nonneg _))⟩
  have hZorder (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) :
      Z i s ≤ A'*Γ*g^4+(A'*Γ*g^2)*Real.exp (-2*s) := by
    exact ((hOrd i hi s hs).2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA'A hΓn) (by positivity))).trans_eq (by ring)
  have hΓg (k : ℕ) : A*Γ*g^k ≤ A'*Γ*g^k := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA'A hΓn) (pow_nonneg hg _)
  have hQ₃ (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) : arity i s 3 ≤ ENNReal.ofReal (A'*Γ*g^4) :=
    (hOrd i hi s hs).2.2.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (hΓg 4))
  have hJ₂ (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) : arityJ i s 2 ≤ ENNReal.ofReal (A'*Γ*g^2) :=
    (hOrd i hi s hs).2.2.2.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (hΓg 2))
  have hJb (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) : ‖j i s‖ ≤ J₀ := by
    have hRad := hrM (hs.2.trans (hNext i hi))
    have hr₁ := (hRad.trans hHalf).trans (by norm_num : (1/2:ℝ) ≤ 1)
    have hπ' := (mul_le_mul_of_nonneg_left hRad (by positivity : 0 ≤ 2*Real.pi)).trans hπ
    have hTime'' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hr s).le hRad 2) hα.le) (by norm_num)).trans hTime'
    exact hJOut (μ i) hr₀ (U i) s hr₁ hπ' hTime'' (.of_forall (hGap i hi s hs))
  have hMass (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) {θ : ℝ} (hp : 0 < θ) :
      ‖physicalArityFullMass (μ i) hp (Vraw i s) 2‖ ≤ A*g^2 := by
    have hh : physicalArityFullMass (μ i) hp (Vraw i s) 2 = physicalArityFullMass (μ i) (ht s) (V i s) 2 :=
      ((hLocal i hi s hs).2.2.2.2 hp).2.1
    rw [hh,← hEq i hi s hs]
    exact (hOrd i hi s hs).2.2.1
  have hZeroPos : (0:ℕ) ≤ n := Nat.zero_le _
  have hZeroMem : 0 ∈ Icc (time 0) (next 0) := by
    refine ⟨hZero.le,?_⟩
    by_cases hn : n=0
    · subst n; exact (if_pos rfl).ge.trans' hT₀
    · exact (if_neg (Ne.symm hn)).ge.trans' (hZero ▸ hTime (Nat.zero_le 1))
  have hQ₀ : physicalMarkedArityProfile (μ 0) (mul_pos hα (sq_pos_of_pos (hr 0))) (V 0 0) (J 0 0) (r 0) 8 2 ≤
      ENNReal.ofReal (A'*Γ*g^2) := by
    have h := hJ₂ 0 hZeroPos 0 hZeroMem
    have hτ : cutoffTime r₀ 0 = (r 0)^2 := cutoffTime_eq_logRadius_sq _ _
    have htEq {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (h : v=w) :
        physicalMarkedArityProfile (μ 0) hv (V 0 0) (J 0 0) (r 0) 8 2 =
          physicalMarkedArityProfile (μ 0) hw (V 0 0) (J 0 0) (r 0) 8 2 := by subst w; rfl
    simpa only [arityJ,htEq (ht 0) (mul_pos hα (sq_pos_of_pos (hr 0))) (congrArg (α*·) hτ)] using h
  have hCdb' (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) {θ : ℝ} (hp : 0 < θ) :
      ‖∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator (μ i) hm hr₀ hp (U i).operator x s‖ ≤ Cb*Γ*g^4 := by
    have hSrc := ((hLocal i hi s hs).2.2.2.2 hp).2.2 (show 0 ≤ A*g^2 by positivity)
      (show 0 ≤ A*g^2 by positivity) (show 0 ≤ A*Γ*g^4 by positivity)
      (hOrd i hi s hs).2.1 ((hEq i hi s hs) ▸ (hOrd i hi s hs).2.2.1) (hOrd i hi s hs).2.2.2.2.2.2.1
    have h1 : (A*g^2)*(A*g^2)+(1+m)*(A*g^2)^2 ≤ (2+m)*A^2*(Γ*g^4) := by
      calc
        _ = (2+m)*A^2*g^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hΓ) (by positivity)
    refine hSrc.2.trans ?_
    calc
      _ = Cdb*(A*Γ*g^4+(A*g^2*(A*g^2)+(1+m)*(A*g^2)^2)) := by ring
      _ ≤ Cdb*(A*Γ*g^4+(2+m)*A^2*(Γ*g^4)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h1 _) hCdb
      _ = Cb*Γ*g^4 := by dsimp only [Cb]; ring
  have hCdj' (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Icc (time i) (next i)) :
      ‖physicalMarkedClockMassDerivative (μ i) hm hr₀ (U i).operator s‖ ≤ Cj*Γ*g^2 := by
    have hRad := hrM (hs.2.trans (hNext i hi))
    have hh := hDj φ W hr₀ hε hCl hδ strength counterterm L (Q i) s (show 0 ≤ A*Γ*g^2 by positivity)
      (hGap i hi s hs) ((hRad.trans hHalf).trans (by norm_num))
      ((pow_le_pow_left₀ (hr s).le hRad 2).trans hHalfR) (hOrd i hi s hs).2.2.2.2.2.2.2.1
    have ha := (hOrd i hi s hs).2.1
    have hb := (hEq i hi s hs) ▸ (hOrd i hi s hs).2.2.1
    have hj := hJb i hi s hs
    have ha' := mul_le_mul ha hj (norm_nonneg _) (by positivity : 0 ≤ A*g^2)
    have hb' := mul_le_mul hb hj (norm_nonneg _) (by positivity : 0 ≤ A*g^2)
    have hG : A*g^2*J₀ ≤ A*J₀*(Γ*g^2) := by
      exact (show A*g^2*J₀ = (A*J₀)*g^2 by ring).le.trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hΓ) (mul_nonneg hAn hJ₀))
    exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left (ha'.trans hG) _) (hb'.trans hG)) hCdj).trans_eq
      (by dsimp only [Cj]; ring))
  let M' := A*g^2
  have hM' : 0 ≤ M' := by dsimp only [M']; positivity
  have hM'A : M' ≤ A := by dsimp only [M']; exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg hg₁ 2) hAn).trans_eq (by simp)
  have hMass' (i : ℕ) (hi : i<n) {θ : ℝ} (hp : 0 < θ) :
      ‖physicalArityFullMass (μ i) hp (Vraw i (time (i+1))) 2‖ ≤ A :=
    (hMass i hi.le _ ⟨hTime (Nat.le_succ i),(if_neg hi.ne).ge⟩ hp).trans hM'A
  have hRight (i : ℕ) (hi : i<n) : time (i+1) ∈ Icc (time (i+1)) (next (i+1)) := by
    refine ⟨le_rfl,?_⟩
    by_cases he : i+1=n
    · rw [show next (i+1) = T from if_pos he,he]
      exact hT
    · exact (if_neg he).ge.trans' (hTime (Nat.le_succ (i+1)))
  have hForcing (i : ℕ) (hi : i≤n) (s : ℝ) (hs : s ∈ Ioo (time i) (next i)) {θ : ℝ} (hp : 0 < θ) :
      ∃ X : ℝ, 0 ≤ X ∧ physicalMarkedMixedRemainderBudget (μ i) (ht s) (r := r s) (V i s) (J i s) ≤ ENNReal.ofReal X ∧
        X+(m*(r s)^2*‖physicalArityFullMass (μ i) (ht s) (V i s) 2‖*‖j i s‖+
          ‖∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator (μ i) hm hr₀ hp (U i).operator x s‖*‖j i s‖+
          ‖physicalArityFullMass (μ i) (ht s) (V i s) 2‖*‖physicalMarkedClockMassDerivative (μ i) hm hr₀ (U i).operator s‖) ≤
          S*(Γ^2*(g^3+g^2*Real.exp (-s))+g^2*R^2) := by
    have hs' := Ioo_subset_Icc_self hs
    have hRr := hrM (hs.2.le.trans (hNext i hi))
    have hz : Z i s ≤ A'*Γ*(g^2*Real.exp (-s)+g^4) := by
      have hs₀ : 0 ≤ s := (hZero ▸ hTime (Nat.zero_le i)).trans hs.1.le
      exact (hZorder i hi s hs').trans (by
        have hExp : Real.exp (-2*s) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith only [hs₀])
        have h := mul_le_mul_of_nonneg_left hExp
          (show 0 ≤ A'*Γ*g^2 by positivity)
        exact (add_le_add_left h _).trans_eq (by ring))
    have hCJ : J₀ ≤ A' := by dsimp only [A']; linarith only [hAn,hCb,hCj,hJY,mul_nonneg (by positivity : 0 ≤ 3*CY) hAn]
    have hB' : Cb ≤ A' := by dsimp only [A']; linarith only [hAn,hCj,hJ₀,hJY,mul_nonneg (by positivity : 0 ≤ 3*CY) hAn]
    have hJ' : Cj ≤ A' := by dsimp only [A']; linarith only [hAn,hCb,hJ₀,hJY,mul_nonneg (by positivity : 0 ≤ 3*CY) hAn]
    have hdb := (hCdb' i hi s hs' hp).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB' hΓn) (pow_nonneg hg 4)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hg hg₁ (by decide : 3 ≤ 4)) (by positivity)))
    have hdj := (hCdj' i hi s hs').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' hΓn) (sq_nonneg _))
    have hb' := (hEq i hi s hs') ▸ (hAorder i hi s hs').2
    have hh := hOrd i hi s hs'
    exact physicalMarkedMixedRemainder_clockEnvelope_of_orders (μ i) (ht s) hm.le hA' hΓ hg hg₁ (hr s) hRr
      (V i s) (J i s) (physicalArityFullMass (μ i) (ht s) (V i s) 2) (j i s)
      (∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator (μ i) hm hr₀ hp (U i).operator x s)
      (physicalMarkedClockMassDerivative (μ i) hm hr₀ (U i).operator s) rfl
      (hh.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (hΓg 2)))
      (hh.2.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (hΓg 2))) (hJ₂ i hi s hs')
      (hh.2.2.2.2.2.2.2.2.trans (ENNReal.ofReal_le_ofReal (hΓg 3))) (hY'' i hi s hs') hz
      ((hJb i hi s hs').trans hCJ) hb' hdb hdj
  let b₀ := A'*g^2
  let Q₀ := A'*Γ*g^2
  let Z₀ := A'*Γ*g^4
  let D₀ := S*(Γ^2*g^3+g^2*R^2)
  let D₁ := S*Γ^2*g^2
  have hBN : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hQN : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hZN : 0 ≤ Z₀ := by dsimp only [Z₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀,S]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁,S]; positivity
  have hE' := hE φ W hr₀ hε hCl hLE' strength counterterm n Q time hTime hZero hT
    (D₀ := D₀) (D₁ := D₁) (I := Q₀) (B₀ := b₀*J₀) hD₀ hD₁ hQN
    (mul_nonneg hBN hJ₀) hHalf hPrefix hRadius hRatio hPost hGeom hRare hMass'
    (fun i hi => hJb (i+1) (Nat.succ_le_of_lt hi) _ (hRight i hi))
    (fun {θ} hp => by
      have h : ‖physicalArityFullMass (μ 0) hp (Vraw 0 0) 2‖ ≤ b₀ :=
        (hMass 0 hZeroPos 0 hZeroMem hp).trans (mul_le_mul_of_nonneg_right hA'A (sq_nonneg _))
      have hEq : physicalArityFullMass (μ 0) hp (V 0 0) 2 = physicalArityFullMass (μ 0) hp (Vraw 0 0) 2 :=
        physicalArityFullMass_validEffectivePath (r₀ := r₀) P L (Q 0) hm hp init 0 2
      change ‖physicalArityFullMass (μ 0) hp (V 0 0) 2‖*‖j 0 0‖ ≤ b₀*J₀
      rw [hEq]
      exact mul_le_mul h (hJb 0 hZeroPos 0 hZeroMem) (norm_nonneg _) hBN)
    hQ₀ (fun i hi s hs {θ} hp => by
      obtain ⟨X,hX,hBnd,hF⟩ := hForcing i hi s hs hp
      refine ⟨X,hX,hBnd,?_⟩
      change X+(m*(r s)^2*‖physicalArityFullMass (μ i) (ht s) (V i s) 2‖*‖j i s‖+
          ‖∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator (μ i) hm hr₀ hp (U i).operator x s‖*‖j i s‖+
          ‖physicalArityFullMass (μ i) (ht s) (V i s) 2‖*‖physicalMarkedClockMassDerivative (μ i) hm hr₀ (U i).operator s‖) ≤
          D₀+D₁*Real.exp (-s)
      exact hF.trans_eq (by dsimp only [D₀,D₁]; ring))
  have hH' := hH φ W hr₀ hε hCl hLH' strength counterterm n Q time hTime hZero hT
    (A := b₀) (M := b₀) (Q₃ := Z₀) (Z₀ := Z₀) (Z₁ := Q₀) hBN hBN hZN hZN hQN
    (hHalf.trans (by norm_num)) hHalfR hPrefix hRadius hRatio hPost hGeom hRare
      (fun i hi s hs => by
        have hb : ‖physicalArityFullMass (μ i) (ht s) (V i s) 2‖ ≤ b₀ := by
          rw [← hEq i hi s hs]
          exact (hAorder i hi s hs).2
        exact ⟨(hAorder i hi s hs).1,hb,hQ₃ i hi s hs,hZorder i hi s hs⟩)
  let F₀ := CE*D₀+J₀*CH*(2*Z₀+3*b₀^2+R^2*b₀)+(1+J₀)*(JE+JH)*L^(-3:ℝ)
  let F₁ := CE*(D₁+Q₀+b₀*J₀)+J₀*CH*Q₀
  let F₂ := J₀*CH*(2*b₀)
  obtain ⟨_,hF₀,hF₁,hF₂,hBudget₀,hBudget₁⟩ := markedRG_clockForcing_coefficients hm.le hA' hΓ hg hg₁ hL₁
    hCE hCH (add_nonneg hJE hJH) hJ₀
  have hRate : 0 ≤ covarianceClockErrorRate strength (4*p) L Rbound := by
    dsimp only [covarianceClockErrorRate]
    positivity
  have hDH : 0 ≤ D := mul_nonneg hAn hRate
  have hCmp' := hCmp φ W hr₀ hε hCl hLcmp' strength counterterm n Q time hTime hZero hT
    (g := g) (κ := κ) (D := D) (F₀ := F₀) (F₁ := F₁) (F₂ := F₂) (B₀ := M') hκ hMargin hDH
    hF₀ hF₁ hF₂ hM' hM'A hHalf hπ hTime' hPrefix hRadius hRatio hPost hGeom hRare
    (fun i hi s hs => ⟨(hOrd i hi s hs).1,(hOrd i hi s hs).2.2.1⟩) (fun i hi s hs => by
      have h₀ := hE' i hi s (Ioo_subset_Icc_self hs)
      have h₁ := mul_le_mul_of_nonneg_left (hH' i hi s hs) hJ₀
      have hJC : JE+J₀*JH ≤ (1+J₀)*(JE+JH) := by
        linarith only [mul_nonneg hJ₀ hJE,hJH]
      have hJump := (mul_le_mul_of_nonneg_left hDrop' (by positivity : 0 ≤ JE+J₀*JH)).trans
        (mul_le_mul_of_nonneg_right hJC (Real.rpow_nonneg hLp (-3:ℝ)))
      refine (add_le_add h₀ h₁).trans ?_
      calc
        _ = (CE*D₀+J₀*CH*(2*Z₀+3*b₀^2+R^2*b₀))+
            F₁*Real.exp (-s)+F₂*Real.exp (-(T-s))+(JE+J₀*JH)*((n:ℝ)*L⁻¹^6) := by dsimp only [F₁,F₂]; ring
        _ ≤ F₀+F₁*Real.exp (-s)+F₂*Real.exp (-(T-s)) := (add_le_add_left hJump _).trans_eq (by dsimp only [F₀]; ring))
  have hΓeq : Γ^2 = (1+Real.log L)^(4*p) := by dsimp only [Γ]; rw [← pow_mul]; congr 1; omega
  have hF_A : A ≤ F := by dsimp only [F]; linarith only [hJcmp,hJ₀,mul_nonneg hCcmp hB']
  have hF_J : J₀ ≤ F := by dsimp only [F]; linarith only [hAn,hJcmp,mul_nonneg hCcmp hB']
  have hF_C : Ccmp*B' ≤ F := by dsimp only [F]; linarith only [hAn,hJcmp,hJ₀]
  have hF_Jc : Jcmp ≤ F := by dsimp only [F]; linarith only [hAn,hJ₀,mul_nonneg hCcmp hB']
  have hInit : ‖j 0 0-1‖ ≤ F*(1+Real.log L)^(4*p)*g^2 := by
    refine hInitj.trans ((mul_le_mul_of_nonneg_right hF_A (sq_nonneg _)).trans ?_)
    rw [← hΓeq]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF hΓ₂) (sq_nonneg _))
  have hT₀' : Ccmp*(F₀+R^2*M'*J₀) ≤ F*((1+Real.log L)^(4*p)*g^3+g^2*R^2+L^(-3:ℝ)) := by
    rw [← hΓeq]
    have h := hBudget₀
    have hM : M' ≤ b₀ := mul_le_mul_of_nonneg_right hA'A (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (sq_nonneg R)) hJ₀) _).trans h) hCcmp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF_C (by positivity)
  have hT₁' : Ccmp*F₁+Ccmp*F₂ ≤ F*(1+Real.log L)^(4*p)*g^2 := by
    rw [← mul_add,← hΓeq]
    calc
      _ ≤ Ccmp*(B'*Γ^2*g^2) := mul_le_mul_of_nonneg_left hBudget₁ hCcmp
      _ = (Ccmp*B')*(Γ^2*g^2) := by ring
      _ ≤ F*(Γ^2*g^2) := mul_le_mul_of_nonneg_right hF_C (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have hJJ : (n:ℝ)*(Jcmp*L⁻¹^6) ≤ F*L^(-2:ℝ) := by
    have hpow : L^(-3:ℝ) ≤ L^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    calc
      _ = Jcmp*((n:ℝ)*L⁻¹^6) := by ring
      _ ≤ Jcmp*L^(-2:ℝ) := mul_le_mul_of_nonneg_left (hDrop'.trans hpow) hJcmp
      _ ≤ _ := mul_le_mul_of_nonneg_right hF_Jc (Real.rpow_nonneg hLp _)
  have hR_sq : R^2 ≤ Rbound^2 := pow_le_pow_left₀ (hr T).le hRbound 2
  have hT₀_bound : Ccmp*(F₀+R^2*M'*J₀) ≤
      F*((1+Real.log L)^(4*p)*g^3+g^2*Rbound^2+L^(-3:ℝ)) :=
    hT₀'.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (add_le_add_left (mul_le_mul_of_nonneg_left hR_sq (sq_nonneg g)) _) _) hF)
  have hDD : D ≤ F*covarianceClockErrorRate strength (4*p) L Rbound := mul_le_mul_of_nonneg_right hF_A hRate
  have hLast := markedResponseErrorBudget_le (R := Rbound) hStr.le hL₁ hT₀ hTL hκ hF (4*p) hDH hJ₀
    hInit hT₀_bound hT₁' hJJ hDD hF_J
  refine ⟨?_,hY'' n le_rfl T ⟨hT,by simp only [next,if_pos rfl,le_refl]⟩⟩
  refine hCmp'.trans ?_
  convert hLast using 1 <;> ring

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_physicalMarkedRG_reference_and_projected_of_arities {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    {m δ α G B c u₀ A strength κ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hG : 0 ≤ G) (hB : 16 ≤ B) (hc : 0 < c) (hu₀ : 0 < u₀) (hA : 1 ≤ A)
    (hStr : 0 < strength) (hκ : 0 < κ) (p : ℕ) :
    ∃ C Y L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Y ∧ 1 ≤ L₀ ∧
      ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε Bclamp L : ℝ} (hε : 0 < ε) (hCl : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (counterterm : ℝ), ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      Bclamp*u₀^2 ≤ 1/8 → |counterterm| * (u₀*ε)^2 ≤ 1/8 →
      ∀ (n : ℕ) (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time 0=0 → time n ≤ T → T ≤ L →
      let r₀ := u₀*ε
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos (mul_pos hu₀ hε) (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos (mul_pos hu₀ hε) s)
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let init := clampedScreeningInitial hCl strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm init (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm init (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let V (i : ℕ) := ordinaryEffectivePath hm r₀ (U i).operator
      let Vraw (i : ℕ) := ordinaryEffectivePath hm r₀ (raw i).operator
      let J (i : ℕ) (s : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ (U i).operator
      let a (i : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ i) (ht s) (V i s) 1‖
      let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) hT (Vraw i s) 2
      let j (i : ℕ) := physicalMarkedClockMass (μ i) (r₀ := r₀) hm (U i).operator
      let Z (i : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 2 => V i s) coarseCovarianceOrder))
      let arity (i : ℕ) (s : ℝ) := physicalArityProfile (μ i) (ht s) (V i s) (r s) 8
      let arityJ (i : ℕ) (s : ℝ) := physicalMarkedArityProfile (μ i) (ht s) (V i s) (J i s) (r s) 8
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      let g := strength*L^(-1/2:ℝ)
      let Γ := (1+Real.log L)^(2*p)
      let D := A*covarianceClockErrorRate strength (4*p) L R
      g ≤ 1 → κ ≤ 1-rgCoefficient*g^2*T →
      (n:ℝ)*L⁻¹^6 ≤ g^2 → (n:ℝ)*L⁻¹^6 ≤ L^(-3:ℝ) →
      (coupling strength ε+r₀^2*|counterterm|)^2+r₀^2*|counterterm| ≤ A*g^2 → ‖j 0 0-1‖ ≤ A*g^2 →
      R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 → 2*((1+α)*r₀^2) ≤ 1 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ G*(lastStep i).radius) →
      (∀ i < n, (μ i) {w | screeningEnergy m hm (lastStep i) (raw i) w 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖b i s-(g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D ∧
        a i s ≤ A*g^2 ∧ ‖b i s‖ ≤ A*g^2 ∧ Z i s ≤ A*Γ*(g^4+g^2*Real.exp (-2*s)) ∧
        arity i s 1 ≤ ENNReal.ofReal (A*Γ*g^2) ∧ arity i s 2 ≤ ENNReal.ofReal (A*Γ*g^2) ∧
        arity i s 3 ≤ ENNReal.ofReal (A*Γ*g^4) ∧ arityJ i s 2 ≤ ENNReal.ofReal (A*Γ*g^2) ∧
        arityJ i s 3 ≤ ENNReal.ofReal (A*Γ*g^3)) →
      ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ C*markedResponseErrorRate strength (4*p) L R ∧
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*cutoffTime r₀ T)
        (physicalRelativeCumulant (μ n) (ht T) (fun _ : Fin 1 => J n T) physicalMeanEndpointOrder)) ≤ Y*Γ*g^2 := by
  obtain ⟨C,Y,L₀,hC,hY,hL₀,h⟩ :=
    φ.exists_physicalMarkedRG_reference_and_projected_of_arities_radius_bound (P := P)
      hm hδ hδsmall hα hα' hG hB hc hu₀ hA hStr hκ p
  refine ⟨C,Y,L₀,hC,hY,hL₀,?_⟩
  intro W ε Bclamp L hε hCl hL counterterm hε₁ hClear hSize hTerm n Q time hTime T hZero hT hTL
  dsimp only
  intro hg₁ hMargin hDrop hDrop' hInitY hInitj hHalf hπ hTime' hInitTime hPrefix hRadius hRatio hPost hGeom hRare hOrd
  exact h W hε hCl hL counterterm hε₁ hClear hSize hTerm n Q time hTime (T := T)
    hZero hT hTL ((u₀*ε)*Real.exp T) le_rfl hg₁ hMargin hDrop hDrop' hInitY hInitj hHalf hπ hTime' hInitTime
    hPrefix hRadius hRatio hPost hGeom hRare hOrd

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_physicalMarkedRG_reference_of_arities {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    {m δ α G B c u₀ A strength κ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : α ≤ 1/4)
    (hG : 0 ≤ G) (hB : 16 ≤ B) (hc : 0 < c) (hu₀ : 0 < u₀) (hA : 1 ≤ A)
    (hStr : 0 < strength) (hκ : 0 < κ) (p : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε Bclamp L : ℝ} (hε : 0 < ε) (hCl : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (counterterm : ℝ), ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      Bclamp*u₀^2 ≤ 1/8 → |counterterm| * (u₀*ε)^2 ≤ 1/8 →
      ∀ (n : ℕ) (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time 0=0 → time n ≤ T → T ≤ L →
      let r₀ := u₀*ε
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos (mul_pos hu₀ hε) (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos (mul_pos hu₀ hε) s)
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let init := clampedScreeningInitial hCl strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm init (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm init (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let V (i : ℕ) := ordinaryEffectivePath hm r₀ (U i).operator
      let Vraw (i : ℕ) := ordinaryEffectivePath hm r₀ (raw i).operator
      let J (i : ℕ) (s : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ (U i).operator
      let a (i : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ i) (ht s) (V i s) 1‖
      let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) hT (Vraw i s) 2
      let j (i : ℕ) := physicalMarkedClockMass (μ i) (r₀ := r₀) hm (U i).operator
      let Z (i : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 2 => V i s) coarseCovarianceOrder))
      let arity (i : ℕ) (s : ℝ) := physicalArityProfile (μ i) (ht s) (V i s) (r s) 8
      let arityJ (i : ℕ) (s : ℝ) := physicalMarkedArityProfile (μ i) (ht s) (V i s) (J i s) (r s) 8
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      let g := strength*L^(-1/2:ℝ)
      let Γ := (1+Real.log L)^(2*p)
      let D := A*covarianceClockErrorRate strength (4*p) L R
      g ≤ 1 → κ ≤ 1-rgCoefficient*g^2*T →
      (n:ℝ)*L⁻¹^6 ≤ g^2 → (n:ℝ)*L⁻¹^6 ≤ L^(-3:ℝ) →
      (coupling strength ε+r₀^2*|counterterm|)^2+r₀^2*|counterterm| ≤ A*g^2 → ‖j 0 0-1‖ ≤ A*g^2 →
      R ≤ 1/2 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 → 2*((1+α)*r₀^2) ≤ 1 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ G*(lastStep i).radius) →
      (∀ i < n, (μ i) {w | screeningEnergy m hm (lastStep i) (raw i) w 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖b i s-(g^2/(1-rgCoefficient*g^2*s):ℝ)‖ ≤ D ∧
        a i s ≤ A*g^2 ∧ ‖b i s‖ ≤ A*g^2 ∧ Z i s ≤ A*Γ*(g^4+g^2*Real.exp (-2*s)) ∧
        arity i s 1 ≤ ENNReal.ofReal (A*Γ*g^2) ∧ arity i s 2 ≤ ENNReal.ofReal (A*Γ*g^2) ∧
        arity i s 3 ≤ ENNReal.ofReal (A*Γ*g^4) ∧ arityJ i s 2 ≤ ENNReal.ofReal (A*Γ*g^2) ∧
        arityJ i s 3 ≤ ENNReal.ofReal (A*Γ*g^3)) →
      ‖j n T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤ C*markedResponseErrorRate strength (4*p) L R := by
  obtain ⟨C,Y,L₀,hC,hY,hL₀,h⟩ := φ.exists_physicalMarkedRG_reference_and_projected_of_arities (P := P)
    hm hδ hδsmall hα hα' hG hB hc hu₀ hA hStr hκ p
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro W ε Bclamp L hε hCl hL counterterm hε₁ hClear hSize hTerm n Q time hTime T hZero hT hTL
  dsimp only
  intro hg₁ hMargin hDrop hDrop' hInitY hInitj hHalf hπ hTime' hInitTime hPrefix hRadius hRatio hPost hGeom hRare hOrd
  exact (h W hε hCl hL counterterm hε₁ hClear hSize hTerm n Q time hTime (T := T)
    hZero hT hTL hg₁ hMargin hDrop hDrop' hInitY hInitj hHalf hπ hTime' hInitTime
    hPrefix hRadius hRatio hPost hGeom hRare hOrd).1

end FixedMass

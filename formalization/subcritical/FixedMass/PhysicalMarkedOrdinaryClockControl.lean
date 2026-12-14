import FixedMass.PhysicalMarkedOrdinaryClockReadout
import FixedMass.PhysicalMarkedOrdinaryMeanCancellation
import FixedMass.PhysicalOrdinaryMassPrefixJump

/-! Cancellation of the ordinary mass defect at fixed observation heat,
driven by current arities and the genuine ordinary screening jumps. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedOrdinaryClockControlUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5400000 in
theorem exists_physicalMarkedOrdinaryClock_mean_control {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1/4) (hG : 0 ≤ G) (hB : 16 ≤ B)
    (hc : 0 < c) (N : ℕ) :
    ∃ C Cj L₀ : ℝ, 0 ≤ C ∧ 0 ≤ Cj ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (time : ℕ → ℝ)
      (hTime : Monotone time) {T : ℝ}, time 0=0 → time n ≤ T →
      ∀ {A M Q₃ Z₀ Z₁ : ℝ}, 0 ≤ A → 0 ≤ M → 0 ≤ Q₃ → 0 ≤ Z₀ → 0 ≤ Z₁ →
      let r (s : ℝ) := r₀*Real.exp s
      let R := r T
      let hr (s : ℝ) := mul_pos hr₀ (Real.exp_pos s)
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let init := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (i : ℕ) := physicalScreeningValidOnProduct hm init (Q i)
      let raw (i : ℕ) := physicalScreeningOnProduct m hm init (Q i)
      let μ (i : ℕ) := physicalScreeningProductLaw P L (Q i)
      let V (i : ℕ) := ordinaryEffectivePath hm r₀ (U i).operator
      let Vraw (i : ℕ) := ordinaryEffectivePath hm r₀ (raw i).operator
      let a (i : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ i) (ht s) (V i s) 1‖
      let b (i : ℕ) (s : ℝ) := physicalArityFullMass (μ i) (ht s) (V i s) 2
      let h (i : ℕ) (s : ℝ) := ((r s)^2:ℝ)*physicalArityFullMass (μ i) hT (Vraw i s) 1+
        (heatContractionConstant:ℝ)*physicalArityFullMass (μ i) hT (Vraw i s) 2
      let Z (i : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 2 => V i s) coarseCovarianceOrder))
      let next (i : ℕ) := if i=n then T else time (i+1)
      let lastStep (i : ℕ) := Q (i+1) (Fin.last i)
      R ≤ 1 → R^2 ≤ 1/2 →
      (∀ i < n, Q (i+1) ∘ Fin.castSucc = Q i) →
      (∀ i < n, (lastStep i).radius = r (time (i+1))) →
      (∀ i ≤ n, (r (next i))^2 ≤ (1+δ/2)*(r (time i))^2) →
      (∀ i ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (time i)) (3*δ) ((U i).operator ω)) →
      (∀ i < n, 2*Real.pi*(lastStep i).radius ≤ 1 ∧ 4*(α*(lastStep i).radius^2) ≤ 1 ∧
        (lastStep i).width = B*(lastStep i).radius ∧ (lastStep i).width ≤ 8 ∧ 0 < (lastStep i).delta ∧
        screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤ G*(lastStep i).radius) →
      (∀ i < n, (μ i) {p | screeningEnergy m hm (lastStep i) (raw i) p 0 < 5*(lastStep i).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), a i s ≤ A ∧ ‖b i s‖ ≤ M ∧
        physicalArityProfile (μ i) (ht s) (V i s) (r s) 8 3 ≤ ENNReal.ofReal Q₃ ∧ Z i s ≤ Z₀+Z₁*Real.exp (-2*s)) →
      ∀ i ≤ n, ∀ s ∈ Ioo (time i) (next i), ‖h i s‖ ≤
        C*(Z₀+Q₃+A*M+A^2+M^2+R^2*M+Z₁*Real.exp (-s)+(A+M)*Real.exp (-(T-s)))+(n:ℝ)*(Cj*L⁻¹^N) := by
  obtain ⟨C₀,K,hC₀,hK,hMean⟩ := exists_physicalOrdinaryMeanClock_cancellation_on_open_pieces hα hα'
  obtain ⟨_,_,D,_,_,hD,hRead⟩ := exists_physicalMarkedOrdinaryClock_readouts hm hα hα'
  obtain ⟨Cj,L₀,hCj,hL₀,hJump⟩ := exists_physicalOrdinaryMassPrefixJump_le (P := P) hm hδ hα hG hB hc N
  let I₀ := heatContractionConstant
  have hI₀ : 0 ≤ I₀ := heatContractionConstant_pos.le
  let C := 2+C₀+(16*K+2*I₀*m)+I₀*D*(2+m)+I₀
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,Cj,L₀,hC,hCj,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hCl hL strength counterterm n Q time hTime T hZero hT A M Q₃ Z₀ Z₁
    hA hM hQ₃ hZ₀ hZ₁ r R hr ht hθ init U raw μ V Vraw a b h Z next lastStep
    hR hHalf hPrefix hRadius hRatio hPost hGeom hRare hOrd i hi s hs
  have hrM : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hNext (k : ℕ) (hk : k≤n) : next k ≤ T := by
    rcases hk.lt_or_eq with hk' | hk'
    · exact (if_neg hk'.ne).le.trans ((hTime (Nat.succ_le_of_lt hk')).trans hT)
    · subst k
      exact (if_pos rfl).le
  let Bdot := D*(Q₃+A*M+(1+m)*M^2)
  have hBdot : 0 ≤ Bdot := by dsimp only [Bdot]; positivity
  have hLocal (k : ℕ) (hk : k≤n) (v : ℝ) (hv : v ∈ Icc (time k) (next k)) :=
    hRead φ W hr₀ hε hCl hδ strength counterterm L (Q k)
      ((pow_le_pow_left₀ (hr _).le (hrM (hNext k hk)) 2).trans hHalf) (hRatio k hk) (hPost k hk) hv
  have hGap (k : ℕ) (hk : k≤n) (ω) : physicalScreeningGapAt m hm
      (mul_pos (Real.exp_pos (time k)) hr₀) (3*δ) ((U k).operator ω) := by
    simpa only [mul_comm r₀] using hPost k hk ω
  have hTimeR (k : ℕ) (hk : k≤n) : (Real.exp (next k)*r₀)^2 ≤ (1+δ/2)*(Real.exp (time k)*r₀)^2 := by
    simpa only [r,mul_comm r₀] using hRatio k hk
  have hBmass (k : ℕ) (hk : k≤n) (v : ℝ) (hv : v ∈ Icc (time k) (next k)) :
      ‖physicalArityFullMass (μ k) hθ (Vraw k v) 2‖ ≤ M := by
    have hEq : physicalArityFullMass (μ k) hθ (Vraw k v) 2 = b k v := ((hLocal k hk v hv).2.2.2.2 hθ).2.1
    rw [hEq]
    exact (hOrd k hk v hv).2.1
  have hSmall (k : ℕ) (hk : k≤n) (v : ℝ) (hv : v ∈ Ioo (time k) (next k)) :
      ‖((r v)^2:ℝ)*physicalArityFullMass (μ k) hθ (Vraw k v) 1‖ ≤ A ∧
      ordinaryCumulantNorm 2 (r v) (removeCumulantDiagonal (α*(r v)^2)
        (physicalRelativeCumulant (μ k) (ht v) (fun _ : Fin 2 => Vraw k v) coarseCovarianceOrder)) ≤
        Z₀+Z₁*Real.exp (-2*v) ∧
      ‖deriv (fun w => physicalArityFullMass (μ k) hθ (Vraw k w) 2) v‖ ≤ Bdot := by
    have hv' := Ioo_subset_Icc_self hv
    obtain ⟨hO,hB,hQ,hZ⟩ := hOrd k hk v hv'
    have hk' := hLocal k hk v hv'
    have hRaw := hk'.2.2.2.2 hθ
    refine ⟨?_,?_,?_⟩
    · have hEq : ‖((r v)^2:ℝ)*physicalArityFullMass (μ k) hθ (Vraw k v) 1‖ = a k v := hRaw.1
      rwa [hEq]
    · exact hk'.2.1.symm ▸ hZ
    · exact (hRaw.2.2 hA hM hQ₃ hO hB hQ).1
  have hJump' (k : ℕ) (hk : k<n) : ‖h (k+1) (time (k+1))-h k (time (k+1))‖ ≤ Cj*L⁻¹^N := by
    have hRadius' : (lastStep k).radius = Real.exp (time (k+1))*r₀ := by
      simpa only [r,mul_comm r₀] using hRadius k hk
    have H := (hJump φ W hr₀ hε hCl hL strength counterterm k Q time (hTime (Nat.le_succ k))
      ((hTime (Nat.succ_le_of_lt hk)).trans hT) (by simpa only [R,r,mul_comm r₀] using hR)
      (hPrefix k hk) hRadius' (by simpa only [next,if_neg hk.ne] using hTimeR k hk.le)
      (hGap k hk.le) (hGap (k+1) (Nat.succ_le_of_lt hk)) (hGeom k hk) (hRare k hk)).2
    simpa only [h,r,mul_comm r₀] using H
  have hTail' : 0 ≤ Cj*L⁻¹^N := by
    have hLp : 0 ≤ L := zero_le_one.trans (hL₀.trans hL)
    positivity
  have hCancel := hMean φ W hm hr₀ hε hCl hδ hθ strength counterterm L n Q time hTime hZero hT
    hA hM hZ₀ hZ₁ hBdot hTail' (by simpa only [R,r,mul_comm r₀] using hHalf) hTimeR hGap hBmass
    (fun k hk v hv => by simpa only [r,mul_comm r₀] using hSmall k hk v hv)
    (fun k hk => by simpa only [h,r,mul_comm r₀] using hJump' k hk) i hi s hs
  have hTV : T ∈ Icc (time n) (next n) := ⟨hT,(if_pos rfl).ge⟩
  have hEnd : ‖h n T‖ ≤ A+I₀*M := by
    have hLoc := hLocal n le_rfl T hTV
    have hRaw := hLoc.2.2.2.2 hθ
    refine (norm_add_le _ _).trans ?_
    change ‖((r T)^2:ℝ)*physicalArityFullMass (μ n) hθ (Vraw n T) 1‖+
      ‖(I₀:ℂ)*physicalArityFullMass (μ n) hθ (Vraw n T) 2‖ ≤ _
    have haEq : ‖((r T)^2:ℝ)*physicalArityFullMass (μ n) hθ (Vraw n T) 1‖ = a n T := hRaw.1
    have hbEq : physicalArityFullMass (μ n) hθ (Vraw n T) 2 = b n T := hRaw.2.1
    rw [haEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hI₀,hbEq]
    exact add_le_add (hOrd n le_rfl T hTV).1 (mul_le_mul_of_nonneg_left (hOrd n le_rfl T hTV).2.1 hI₀)
  let τ := R^2
  let E₀ := C₀*Z₀+(16*K+2*I₀*m)*τ*M+2*A^2+I₀*Bdot
  let E₁ := C₀*Z₁
  have hCancel' : ‖h i s‖ ≤ Real.exp (-2*(T-s))*‖h n T‖+(E₀+E₁*Real.exp (-2*s))/2+(n:ℝ)*(Cj*L⁻¹^N) := by
    simpa only [h,E₀,E₁,τ,R,r,mul_comm r₀] using hCancel
  have hs₀ : 0 ≤ s := (hZero ▸ hTime (Nat.zero_le i)).trans hs.1.le
  have hsT : s ≤ T := hs.2.le.trans (hNext i hi)
  have hPos₁ : 0 ≤ 16*K+2*I₀*m := by positivity
  have hPos₂ : 0 ≤ I₀*D*(2+m) := by positivity
  have hCC₀ : C₀ ≤ C := by dsimp only [C]; linarith only [hPos₁,hPos₂,hI₀]
  have hE₀ : (E₀:ℝ)/2 ≤ C*(Z₀+Q₃+A*M+A^2+M^2+R^2*M) := by
    have h₁ : 16*K+2*I₀*m ≤ C := by dsimp only [C]; linarith only [hC₀,hPos₂,hI₀]
    have h₂ : (2:ℝ) ≤ C := by dsimp only [C]; linarith only [hC₀,hPos₁,hPos₂,hI₀]
    have h₃ : I₀*D ≤ C := by
      have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2+m by linarith only [hm]) (mul_nonneg hI₀ hD)
      dsimp only [C]
      have h₄ : 0 ≤ 16*K+2*I₀*m := by positivity
      linarith only [h,h₄,hC₀,hI₀]
    have h₄ : I₀*D*(1+m) ≤ C := by
      have h := mul_le_mul_of_nonneg_left (show 1+m ≤ 2+m by linarith) (mul_nonneg hI₀ hD)
      dsimp only [C]
      have h₅ : 0 ≤ 16*K+2*I₀*m := by positivity
      linarith only [h,h₅,hC₀,hI₀]
    have hPos : 0 ≤ E₀ := by dsimp only [E₀,τ]; positivity
    exact (div_le_self hPos (by norm_num)).trans (by
      dsimp only [E₀,τ,Bdot]
      linarith only [mul_le_mul_of_nonneg_right hCC₀ hZ₀,mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg R) hM),
        mul_le_mul_of_nonneg_right h₂ (sq_nonneg A),mul_le_mul_of_nonneg_right h₃ hQ₃,
        mul_le_mul_of_nonneg_right h₃ (mul_nonneg hA hM),mul_le_mul_of_nonneg_right h₄ (sq_nonneg M)])
  have hE₁ : E₁*Real.exp (-2*s)/2 ≤ C*(Z₁*Real.exp (-s)) := by
    have h₁ : 0 ≤ E₁*Real.exp (-2*s) := mul_nonneg (mul_nonneg hC₀ hZ₁) (Real.exp_nonneg _)
    have hExp : Real.exp (-2*s) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith only [hs₀])
    refine (div_le_self h₁ (by norm_num)).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hCC₀ hZ₁) hExp
      (Real.exp_nonneg _) (mul_nonneg hC hZ₁)).trans_eq (by ring)
  have hEnd' : Real.exp (-2*(T-s))*‖h n T‖ ≤ C*((A+M)*Real.exp (-(T-s))) := by
    have hA' : 1 ≤ C := by dsimp only [C]; linarith only [hC₀,hPos₁,hPos₂,hI₀]
    have hM' : I₀ ≤ C := by dsimp only [C]; linarith only [hC₀,hPos₁,hPos₂]
    have hh := hEnd.trans (add_le_add (le_mul_of_one_le_left hA hA') (mul_le_mul_of_nonneg_right hM' hM))
    have hExp : Real.exp (-2*(T-s)) ≤ Real.exp (-(T-s)) := Real.exp_le_exp.mpr (by linarith only [hsT])
    exact (mul_le_mul hExp hh (norm_nonneg _)
      (Real.exp_nonneg _)).trans_eq (by ring)
  refine hCancel'.trans ?_
  calc
    _ = (Real.exp (-2*(T-s))*‖h n T‖+E₀/2+E₁*Real.exp (-2*s)/2)+(n:ℝ)*(Cj*L⁻¹^N) := by ring
    _ ≤ _ := (add_le_add_right (add_le_add (add_le_add hEnd' hE₀) hE₁) _).trans_eq (by ring)

end FixedMass

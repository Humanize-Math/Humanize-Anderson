import FixedMass.PhysicalHigherValidCumulantSchedule

/-! Higher ordinary cumulants through the final partial screened
interval at the same observation radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalHigherValidPrefixFlowUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2700000 in
theorem exists_physicalHigherOrdinaryValidPrefix_bound {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (hA : 0 ≤ A)
    (hB : 16 ≤ B) (hc : 0 < c) (hM : 0 ≤ M) {k : ℕ} (hk : 3 ≤ k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
    ∃ C D L₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L g : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → 0 ≤ g → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) {T : ℝ},
      t n ≤ T →
      let r (s : ℝ) := Real.exp s*r₀
      let hR (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hHeat (s : ℝ) := mul_pos hα (sq_pos_of_pos (hR s))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let F (j : ℕ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (hHeat T) U L (Q j) k
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (physicalScreeningProductLaw P L (Q j))
        (hHeat s) (ordinaryEffectivePath hm r₀ (U' j).operator s) (r s) 8
      let S (j : ℕ) := Q (j+1) (Fin.last j)
      let b (j : ℕ) := if j=n then T else t (j+1)
      r T ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (S j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hR (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(S j).radius ≤ 1 ∧ 4*(α*(S j).radius^2) ≤ 1 ∧
        (S j).width = B*(S j).radius ∧ (S j).width ≤ 8 ∧ 0 < (S j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ A*(S j).radius) →
      (∀ j < n, (physicalScreeningProductLaw P L (Q j))
        {p | screeningEnergy m hm (S j) (physicalScreeningOnProduct m hm U (Q j)) p 0 < 5*(S j).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j ≤ n, ∀ s ∈ Ioc (t j) (b j), ∀ l, 1 ≤ l → l ≤ k+1 → q j s l ≤ ENNReal.ofReal (M*g^l)) →
      aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8 (F n T) ≤
        aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8 (F 0 (t 0)) +
          ENNReal.ofReal (C*g^(k+1)/(2*(k : ℝ)-4))+(n : ℝ≥0∞)*ENNReal.ofReal (D*L⁻¹^N) := by
  obtain ⟨C,D,L₀,hC,hD,hL₀,hPrefix⟩ := exists_physicalHigherOrdinaryValidSchedule_bound (P := P)
    hm hδ hα hα₁ hA hB hc hM hk e N
  obtain ⟨C',hC',hFinal⟩ := exists_physicalValidHigherOrdinaryInterval_bound hα hα₁ hk e hM
  refine ⟨C+C',D,L₀,add_nonneg hC hC',hD,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L g hr₀ hε hBclamp hL hg strength counterterm n Q t ht T hnT
    r hR hHeat U U' F q S b hRT hPre hRadius hRatio hPost hGeom hRare hCrude
  have hβ {j : ℕ} (hj : j < n) : b j = t (j+1) := if_neg hj.ne
  have hLast : b n = T := if_pos rfl
  have hh := hPrefix φ W hr₀ hε hBclamp hL hg strength counterterm n Q t ht hnT
    hRT hPre hRadius (fun j hj ↦ hβ hj ▸ hRatio j hj.le) hPost hGeom hRare
    (fun j hj ↦ hβ hj ▸ hCrude j hj.le)
  have h := @hFinal Ω _ P _ φ W m r₀ δ ε Bclamp hm hr₀ hδ hε hBclamp strength counterterm L n
    (Q n) (t n) T T g hnT le_rfl hg hRT (hLast ▸ hRatio n le_rfl) (hPost n le_rfl)
    (hLast ▸ hCrude n le_rfl)
  have hF (s : ℝ) : physicalHeatCumulant (physicalScreeningProductLaw P L (Q n)) (hHeat T)
      (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (U' n).operator s) = F n s :=
    physicalHeatCumulant_validEffectivePath (I := Fin k) P L (Q n) (r₀ := r₀) hm (hHeat T) U s
  let K := 2*(k : ℝ)-4
  have hK : 0 < K := by
    have h₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [K]
    linarith
  change aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8
      (physicalHeatCumulant (physicalScreeningProductLaw P L (Q n)) (hHeat T)
        (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (U' n).operator T)) ≤
    aritySpatialScale (r T) k*endpointAnchoredNorm (r T) 8
      (physicalHeatCumulant (physicalScreeningProductLaw P L (Q n)) (hHeat T)
        (fun _ : Fin k ↦ ordinaryEffectivePath hm r₀ (U' n).operator (t n))) +
          ∫⁻ s in Ioc (t n) T,ENNReal.ofReal (C'*g^(k+1)*Real.exp (-K*(T-s))) at h
  rw [hF,hF] at h
  have hDec := lintegral_Ioc_clock_exp_le (D := C'*g^(k+1)) hnT le_rfl hK (mul_nonneg hC' (pow_nonneg hg _))
  refine h.trans ((add_le_add hh hDec).trans_eq ?_)
  have hCC : C*g^(k+1)/K+C'*g^(k+1)/K = (C+C')*g^(k+1)/K := by ring
  have hSum : ENNReal.ofReal (C*g^(k+1)/K)+ENNReal.ofReal (C'*g^(k+1)/K) =
      ENNReal.ofReal ((C+C')*g^(k+1)/K) := by
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg hC (pow_nonneg hg _)) hK.le)
      (div_nonneg (mul_nonneg hC' (pow_nonneg hg _)) hK.le),hCC]
  change _ = _ + ENNReal.ofReal ((C+C')*g^(k+1)/K) + _
  rw [← hSum]
  abel

end FixedMass

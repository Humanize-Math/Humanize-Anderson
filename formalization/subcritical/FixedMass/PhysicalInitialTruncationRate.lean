import FixedMass.PhysicalInitialTruncationBound
import FixedMass.PhysicalNonlinearMeshRates

/-! The physical initial diagonal error obeys the single-increment
concentration rate at the microscopic radius, including the actual
rounded mesh and a fixed number of colours. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_measure_physicalInitialTruncationPairing_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B c strength K : ℝ} (hB : 0 < B) (hc : 0 < c) (hg : 0 < strength) (hK : 0 < K) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧ ∀ {ε r H z : ℝ} [Fact (0 < (1 : ℝ)/r)],
      0 < ε → ε < 1 → 0 < r → 0 < H → 0 < z → c*ε ≤ r → c*ε ≤ 1 →
      ε*(2*(φ.radius+3)) < 1 → ∀ (ψ : C(UnitTorus, ℝ)),
      (∀ x, |ψ x| ≤ (H/r^2)*coarsePolynomialWeight r x) →
      ∀ {n : ℕ} (q : Fin n → ScreeningRadius),
      let L := logCutoff ε
      let μ := physicalScreeningProductLaw P L q
      μ.real {p : Ω × (Fin n → UnitTorusCandidate) |
        C*H*(z/Real.sqrt L+z^2*(c*ε/r)^2) <
          |∫ x, ψ x*physicalInitialTruncationError φ W B strength ε p.1 x|} ≤
        M*Real.exp (-(K*L*z^2)) := by
  obtain ⟨A,hA,hBern⟩ := exists_measure_physicalInitialTruncationCellSum_abs_gt_le φ W hB hc
  obtain ⟨D,hD,hWeights⟩ := exists_coarseMeshWeight_scaled_sums_le
  let b := ⌈1+4*φ.radius/c⌉₊
  let M := (((2*b+1)^4 : ℕ) : ℝ)
  let v₀ := (3:ℝ)^6*D
  let cabs := 16*Real.exp 5
  let C₁ := M*(8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*A*strength^2*Real.sqrt (v₀*K)
  let C₂ := M*8*cabs*A*strength^2*(3:ℝ)^6*K
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁,cabs]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂,cabs]; positivity
  refine ⟨C₁+C₂,4*M,by positivity,by positivity,?_⟩
  intro ε r H z _ hε hε₁ hr hH hz hρr hρ₁ hClear ψ hψ n q L μ
  let ρ := c*ε
  have hρ : 0 < ρ := mul_pos hc hε
  have hL : 0 < L := logCutoff_pos hε hε₁
  let N := ⌈1/ρ⌉₊
  have hNle : 1/ρ ≤ (N : ℝ) := Nat.le_ceil _
  have hNreal : 0 < (N : ℝ) := (div_pos zero_lt_one hρ).trans_le hNle
  have hN₀ : 0 < N := by exact_mod_cast hNreal
  have hNhi : 1/(N : ℝ) ≤ ρ := by
    exact (div_le_iff₀ hNreal).2 (by
      have h := (div_le_iff₀ hρ).1 hNle
      simpa only [mul_comm] using h)
  have hNρ : (N : ℝ)*ρ ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ 1/ρ by positivity)).le hρ.le
    rw [add_mul,div_mul_cancel₀ _ hρ.ne',one_mul] at h
    change (N : ℝ)*ρ ≤ 1+ρ at h
    have h₁ : ρ ≤ 1 := hρ₁
    linarith only [h,h₁]
  have hNlo : ρ/2 ≤ 1/(N : ℝ) := by
    apply (le_div_iff₀ hNreal).2
    linarith only [hNρ,show ρ/2*(N : ℝ) = (N : ℝ)*ρ/2 by ring]
  have hcN : ε*(N : ℝ) ≤ 2/c := (le_div_iff₀ hc).2 (by
    change (N : ℝ)*(c*ε) ≤ 2 at hNρ
    linarith only [hNρ,show ε*(N : ℝ)*c = (N : ℝ)*(c*ε) by ring])
  have hColour : 2*(1/(2*(N : ℝ))+ε*φ.radius) ≤ (b : ℝ)/(N : ℝ) := by
    apply (le_div_iff₀ hNreal).2
    have h : 2*(1/(2*(N : ℝ))+ε*φ.radius)*(N : ℝ) = 1+2*φ.radius*(ε*N) := by
      field_simp [hNreal.ne']; ring
    rw [h]
    have hMul := mul_le_mul_of_nonneg_left hcN (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) φ.radius_nonneg)
    refine (add_le_add_left hMul 1).trans ?_
    exact (show 1+2*φ.radius*(2/c) ≤ 1+4*φ.radius/c from le_of_eq (by ring)).trans (Nat.le_ceil _)
  let τ := K*L*z^2
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let qRel := ρ/r
  let v := qRel^4*(∑ u, coarseMeshWeight N r u ^ 2)
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hV : v ≤ v₀ := (hWeights hN₀ hr hρ hρr hNlo hNhi).2
  let s := A*H*(coupling strength ε)^2
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*s*Real.sqrt (v*τ) +
    8*cabs*s*((3:ℝ)^6*qRel^2)*τ
  have hJ := hBern (b := b) hN₀ hε hε₁ hg hr hH hτ hClear hNhi hρr hColour ψ hψ L q
  have hPair : μ.real {p : Ω × (Fin n → UnitTorusCandidate) | M*a <
      |∫ x, ψ x*physicalInitialTruncationError φ W B strength ε p.1 x|} ≤ 4*M*Real.exp (-τ) := by
    simpa only [μ,M,a,v,s,cabs,qRel,ρ,sum_physicalInitialTruncationCells_eq_diagonal_pairing φ W hN₀] using hJ
  have hs' : s = A*H*strength^2/L := by
    dsimp only [s,coupling]
    change A*H*(strength/Real.sqrt L)^2 = _
    rw [div_pow,Real.sq_sqrt hL.le]
    ring
  have hRoot : Real.sqrt (v*τ) ≤ Real.sqrt (v₀*K)*Real.sqrt L*z := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hV hτ.le)).trans_eq ?_
    rw [show v₀*τ = (v₀*K)*(L*z^2) by dsimp only [τ]; ring,
      Real.sqrt_mul (show 0 ≤ v₀*K by dsimp only [v₀]; positivity),
      Real.sqrt_mul hL.le,Real.sqrt_sq hz.le]
    ring
  have hStep : M*a ≤ C₁*H*(z/Real.sqrt L)+C₂*H*(z^2*qRel^2) := by
    dsimp only [a]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRoot (by dsimp only [cabs]; positivity))
        hM.le).trans_eq ?_
      rw [hs']
      have hFactor : Real.sqrt L/L = (Real.sqrt L)⁻¹ := by
        apply (div_eq_iff hL.ne').2
        calc
          _ = (Real.sqrt L)⁻¹*(Real.sqrt L)^2 := by
            rw [pow_two,← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 hL).ne',one_mul]
          _ = _ := by rw [Real.sq_sqrt hL.le]
      calc
        _ = C₁*H*z*(Real.sqrt L/L) := by dsimp only [C₁]; ring
        _ = _ := by rw [hFactor,div_eq_mul_inv]; ring
    · rw [hs']
      apply le_of_eq
      calc
        _ = (C₂*H*(z^2*qRel^2))*(L*L⁻¹) := by dsimp only [C₂,τ]; ring
        _ = _ := by rw [mul_inv_cancel₀ hL.ne',mul_one]
  have hTotal : M*a ≤ (C₁+C₂)*H*(z/Real.sqrt L+z^2*qRel^2) := by
    refine hStep.trans ?_
    have hExtra : 0 ≤ C₁*H*(z^2*qRel^2)+C₂*H*(z/Real.sqrt L) := by positivity
    nlinarith only [hExtra]
  exact (measureReal_mono (fun _ hp ↦ hTotal.trans_lt hp)).trans hPair

end FixedMass

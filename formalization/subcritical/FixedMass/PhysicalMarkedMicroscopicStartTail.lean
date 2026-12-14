import FixedMass.PhysicalMarkedMicroscopicMesh
import FixedMass.PhysicalMarkedMicroscopicRate

/-! The exact microscopic initial marked state has a vanishing centered
tensor threshold at any prescribed logarithmic large-deviation cost. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedMicroscopicStartTail_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_eventually_measure_physicalMarked_microscopic_state_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} {m δ α c J H Aclip strength c₀ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (hJ : 0 < J) (hH : 0 < H) (hAclip : 0 ≤ Aclip) (hStrength : 0 < strength) (hc₀ : 0 < c₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε r Bclamp C : I → ℝ) (hε : ∀ i, 0 < ε i) (hr : ∀ i, 0 < r i) (hB : ∀ i, 0 ≤ Bclamp i)
    (ψ : I → C(UnitTorus × UnitTorus, ℝ)) :
    let L (i : I) := logCutoff (ε i)
    let ρ (i : I) := c*ε i
    let q (i : I) := ρ i/r i
    let qEmpty : Fin 0 → ScreeningRadius := Fin.elim0
    let μ (i : I) := physicalScreeningProductLaw P (L i) qEmpty
    let U (i : I) := physicalScreeningOnProduct m hm
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i))
        (φ.measurable_sample W (ε i))) qEmpty
    let Z (i : I) := centeredKernelStatistic (μ i)
      (physicalMarkedStateCellPairing hm (mul_pos hc (hε i)) hα (U i) (ψ i) univ)
    Tendsto L l atTop → Tendsto q l (𝓝[>] (0:ℝ)) →
    (∀ᶠ i in l, c₀*(L i)^(-(20:ℝ)) ≤ q i) →
    (∀ᶠ i in l, ε i < 1 ∧ ε i*(2*(φ.radius+3)) < 1 ∧ Bclamp i*c^2 ≤ 1/8 ∧
      |C i| * (ρ i)^2 ≤ 1/8 ∧ |C i| * (ρ i)^2 ≤ Aclip*coupling strength (ε i)^2 ∧
      ρ i ≤ r i ∧ ρ i ≤ 1/2 ∧ 2*Real.pi*ρ i ≤ 1 ∧ 4*(α*(ρ i)^2) ≤ 1) →
    (∀ᶠ i in l, ∀ x y, ‖ψ i (x,y)‖ ≤ H/(r i)^4*coarsePolynomialWeight (r i) x) →
    ∃ E : I → ℝ, Tendsto E l (𝓝 0) ∧ ∀ᶠ i in l,
      (μ i) {ω | E i < |Z i ω|} ≤ ENNReal.ofReal (Real.exp (-(J*L i))) := by
  intro L ρ q qEmpty μ U Z hL hq hLo hGeom hWeight
  let β (i : I) := coupling strength (ε i)+(ρ i)^2*|C i|
  let K := strength+Aclip*strength^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hβ : ∀ᶠ i in l, β i*Real.sqrt (L i) ≤ K := by
    filter_upwards [hL.eventually_ge_atTop (1:ℝ),hGeom] with i hi h
    have hS : 1 ≤ Real.sqrt (L i) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hi
    have hS₀ : 0 < Real.sqrt (L i) := zero_lt_one.trans_le hS
    have hCi : (ρ i)^2*|C i| ≤ Aclip*coupling strength (ε i)^2 := by simpa only [mul_comm] using h.2.2.2.2.1
    change (coupling strength (ε i)+(ρ i)^2*|C i|)*Real.sqrt (L i) ≤ strength+Aclip*strength^2
    calc
      _ ≤ (coupling strength (ε i)+Aclip*coupling strength (ε i)^2)*Real.sqrt (L i) :=
        mul_le_mul_of_nonneg_right (add_le_add_left hCi _) hS₀.le
      _ = strength+(Aclip*strength^2)/Real.sqrt (L i) := by
        change (strength/Real.sqrt (L i)+Aclip*(strength/Real.sqrt (L i))^2)*Real.sqrt (L i) = _
        have hCancel (z : ℝ) (hz : z ≠ 0) :
            (strength/z+Aclip*(strength/z)^2)*z = strength+(Aclip*strength^2)/z := by
          field_simp [hz]
          <;> ring
        exact hCancel _ hS₀.ne'
      _ ≤ _ := add_le_add_left (div_le_self (by positivity) hS) _
  obtain ⟨B,γ,D,hB₀,hγ,hD,hMesh⟩ :=
    φ.exists_measure_physicalMarkedMicroscopicStatePairing_abs_gt_le (P := P) hm hδ hδsmall hα hc
  obtain ⟨E,hE,hRate⟩ := exists_eventually_markedMicroscopic_rate_parameters hB₀.le hγ hD hJ hc₀ hK hH
    L q β hL hq hLo hβ
  refine ⟨E,hE,?_⟩
  filter_upwards [hGeom,hWeight,hRate] with i hg hψ hri
  obtain ⟨hε₁,hClear,hSize,hTerm,_,hρr,hHalf,hπ,hTime⟩ := hg
  obtain ⟨n₀,τ,hn,hτ,hThresh,hCost⟩ := hri
  have hρ : 0 < ρ i := mul_pos hc (hε i)
  let M := ⌈1/(ρ i)⌉₊
  have hMle : 1/(ρ i) ≤ (M:ℝ) := Nat.le_ceil _
  have hMreal : 0 < (M:ℝ) := (div_pos one_pos hρ).trans_le hMle
  have hM₀ : 0 < M := by exact_mod_cast hMreal
  have hMhi : 1/(M:ℝ) ≤ ρ i :=
    (div_le_iff₀ hMreal).mpr (by simpa only [mul_comm] using (div_le_iff₀ hρ).mp hMle)
  have hMρ : (M:ℝ)*ρ i ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (one_div_nonneg.mpr hρ.le)).le hρ.le
    rw [add_mul,div_mul_cancel₀ _ hρ.ne',one_mul] at h
    linarith only [h,hHalf]
  have hMlo : ρ i/2 ≤ 1/(M:ℝ) := (le_div_iff₀ hMreal).mpr (by nlinarith only [hMρ])
  letI : Fact (0 < (1:ℝ)/ρ i) := ⟨one_div_pos.mpr hρ⟩
  letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
  have h := hMesh (L := L i) hM₀ W (hB i) (hε i) (hr i) hStrength hε₁ hClear hSize
    hTerm hρr hHalf hπ hTime hMlo hMhi qEmpty (ψ i) hH hn hτ hψ
  have hReal : (μ i).real {ω | E i < |Z i ω|} ≤ Real.exp (-(J*L i)) :=
    (measureReal_mono (fun _ hw => hThresh.trans_lt hw)).trans (h.trans hCost)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hReal

end FixedMass

import FixedMass.RareMarkedCenteredSmoothProbe
import FixedMass.RareMarkedWeightedTail
import FixedMass.RareMarkedActualAddition
import FixedMass.RareRayleighEarlierRadius

/-! Cell mass and exterior localization of the true centered marked
response of a fixed compact smooth physical probe. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance rareMarkedCenteredCellBoundsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareTorusProjection4_dist_le (x y : Coordinates 4) :
    dist (torusProjection4 1 x) (torusProjection4 1 y) ≤ dist x y := by
  simpa only [dist_eq_norm] using unitTorusProjection_dist_le_inf_norm x y

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem RareRayleighScales.exists_eventually_centeredMarked_probe_cell_and_exterior
    (d : RareRayleighScales) {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (k : RareWeakPDETest) :
    let ρ (j n : ℕ) := d.L n*Real.sqrt (d.τ j n)
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (ω n))
    ∃ C ≥ 0,
      (∀ j, ∀ᶠ n in atTop, ∀ x : Coordinates 4,
        (∫ y in closedBall x (ρ j n), (W (j,n) k.asLp y)^2) ≤ (C*(ρ j n)^2)^2) ∧
      (∀ j ε, 0 < ε → ∃ M ≥ 0, ∀ᶠ n in atTop,
        (∫ y in (closedBall (0 : Coordinates 4) M)ᶜ, (W (j,n) k.asLp y)^2) ≤ ε^2) := by
  intro ρ W
  obtain ⟨M₀,A,D,hM₀,hA,hD,hProbe⟩ := d.exists_eventually_rareCentered_marked_unit_probe hm k
  obtain ⟨Kc,hKc,hCell⟩ := exists_physical_marked_cell_bound hm hδ hα
  obtain ⟨κ,Kt,hκ,hKt,hTail⟩ := exists_physical_marked_tail_bound hm hδ hα
  let C := Kc*(A+4*D)
  let B := Kt*(4*(‖k.negativeLaplacianAsLp‖+m*‖k.asLp‖)+‖k.asLp‖)
  have hC : 0 ≤ C := mul_nonneg hKc (add_nonneg hA (by positivity))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBoth (j : ℕ) : ∀ᶠ n in atTop,
      0 < ρ j n ∧ ρ j n ≤ 2 ∧
      (∀ x : Coordinates 4, (∫ y in closedBall x (ρ j n), (W (j,n) k.asLp y)^2) ≤ (C*(ρ j n)^2)^2) ∧
      (∀ M ≥ 0, (∫ y in (closedBall (0 : Coordinates 4) M)ᶜ, (W (j,n) k.asLp y)^2) ≤
        (B*Real.exp ((κ/(ρ j n))*(2*Real.pi*M₀-2*M/3)))^2) := by
    have hR : Tendsto (fun n => Real.sqrt (d.τ j n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (d.raw_time_lim j)
    have hR' : Tendsto (ρ j) atTop (𝓝 (d.η j)) := by
      simpa only [ρ,div_inv_eq_mul,mul_comm] using d.relativeRadius_lim j
    have hSmall : Tendsto (fun n => 2*Real.pi*Real.sqrt (d.τ j n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hR.const_mul (2*Real.pi)
    filter_upwards [hProbe,hR.eventually_le_const zero_lt_one,hSmall.eventually_le_const zero_lt_one,
      hR'.eventually_le_const (lt_of_le_of_lt (d.hη₁ j) (by norm_num : (1:ℝ) < 2))] with n hn hr₁ hs hρ₂
    let L := d.L n
    letI : Fact (0 < L) := d.hL₀ n
    have hL : 0 < L := (d.hL₀ n).out
    let r := Real.sqrt (d.τ j n)
    have hr : 0 < r := Real.sqrt_pos.mpr (d.hτ₀ j n)
    have hρ : 0 < ρ j n := mul_pos hL hr
    have hρsq : (ρ j n)^2 ≤ 4 := (pow_le_pow_left₀ hρ.le hρ₂ 2).trans_eq (by norm_num)
    obtain ⟨q,hq,hE,hAq,hDq,hSupp,hNq,hND⟩ := hn
    let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
    let V := effectivePotential K ((U j n).operator (ω n))
    let S := terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
    let Wunit := (1+K*V)*S
    have hTime : r^2 = d.τ j n := Real.sq_sqrt (d.hτ₀ j n).le
    have hK : K = cutoffGreen m (d.τ j n) hm (d.hτ₀ j n) := by
      change cutoffGreen m (r^2) hm (pow_pos hr 2) = _
      congr 1
    have hS : S = terminalSmoothing α (d.τ j n) hα.le (d.hτ₀ j n) := by
      change terminalSmoothing α (r^2) hα.le (pow_pos hr 2) = _
      congr 1
    have hWunit : Wunit = d.markedResponse hm hα.le (fun i l => (U i l).operator (ω l)) j n := by
      dsimp only [Wunit,V,markedResponse]
      rw [hK,hS]
    have hW : W (j,n) k.asLp = rareCenteredUnitRealification L (Wunit q) := by
      change rareCenteredRealize (rareTransportOperator L
        (d.markedResponse hm hα.le (fun i l => (U i l).operator (ω l)) j n)) k.asLp = _
      rw [← hWunit,← hE]
      exact rareCenteredUnitRealification_apply_transport L Wunit q hq
    refine ⟨hρ,hρ₂,?_,?_⟩
    · intro x
      let x₀ := torusProjection4 1 (L⁻¹ • x)
      let TorusBall := closedBall x₀ r
      have hT (z : Coordinates 4) (_ : z ∈ centeredFundamentalCell4 L) (hz : z ∈ closedBall x (ρ j n)) :
          rareTorusDilation L (torusProjection4 L z) ∈ TorusBall := by
        apply mem_closedBall.mpr
        rw [rareTorusDilation_projection]
        calc
          _ ≤ dist (L⁻¹ • z) (L⁻¹ • x) := rareTorusProjection4_dist_le _ _
          _ = L⁻¹*dist z x := by rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
          _ ≤ L⁻¹*ρ j n := mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (inv_nonneg.mpr hL.le)
          _ = r := by change L⁻¹*(L*r) = r; rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
      have hComp := rareCenteredUnitRealification_integral_sq_le_restricted L (Wunit q)
        (closedBall x (ρ j n)) isClosed_closedBall.measurableSet TorusBall isClosed_closedBall.measurableSet hT
      have hRaw := hCell hr hr₁ hs (U j n) (ω n) (hGap j n) x₀ q
        (mul_nonneg (sq_nonneg L) hA) (mul_nonneg (pow_nonneg hL.le _) hD) hAq hDq
      have hRaw' : ‖restrictedTorusL2 TorusBall isClosed_closedBall.measurableSet (Wunit q)‖ ≤ C*(ρ j n)^2 := by
        refine hRaw.trans ?_
        calc
          _ = Kc*(ρ j n)^2*(A+(ρ j n)^2*D) := by change _ = Kc*(L*r)^2*(A+(L*r)^2*D); ring
          _ ≤ Kc*(ρ j n)^2*(A+4*D) := mul_le_mul_of_nonneg_left
            (add_le_add_left (mul_le_mul_of_nonneg_right hρsq hD) A) (by positivity)
          _ = _ := by dsimp only [C]; ring
      rw [hW]
      exact hComp.trans (pow_le_pow_left₀ (norm_nonneg _) hRaw' 2)
    · intro M hM
      let TorusExterior := (closedBall (0:UnitTorus) (L⁻¹*M))ᶜ
      have hT (z : Coordinates 4) (hz : z ∈ centeredFundamentalCell4 L) (hz' : z ∈ (closedBall 0 M)ᶜ) :
          rareTorusDilation L (torusProjection4 L z) ∈ TorusExterior := by
        intro hzOut
        have hN := (rareTorusDilation_closedBall_origin_iff L (torusProjection4 L z) M).1 hzOut
        rw [rareCenteredRepresentative_projection L hz] at hN
        exact hz' (by rwa [mem_closedBall,dist_zero_right])
      have hComp := rareCenteredUnitRealification_integral_sq_le_restricted L (Wunit q)
        (closedBall (0:Coordinates 4) M)ᶜ isClosed_closedBall.measurableSet.compl
        TorusExterior isClosed_closedBall.measurableSet.compl hT
      have hRaw := hTail hr hr₁ hs (U j n) (ω n) (hGap j n) 0 q (L⁻¹*M₀) (L⁻¹*M) hSupp
      have hNorm : r^2*‖bareDomainOperator m q‖+‖(q:UnitTorusL2)‖ ≤
          4*(‖k.negativeLaplacianAsLp‖+m*‖k.asLp‖)+‖k.asLp‖ := by
        refine add_le_add ((mul_le_mul_of_nonneg_left hND (sq_nonneg r)).trans ?_) hNq
        rw [show r^2*(L^2*(‖k.negativeLaplacianAsLp‖+m*‖k.asLp‖)) =
          (ρ j n)^2*(‖k.negativeLaplacianAsLp‖+m*‖k.asLp‖) by change _ = (L*r)^2*_; ring]
        exact mul_le_mul_of_nonneg_right hρsq (by positivity)
      have hExp : (κ/r)*(2*Real.pi*(L⁻¹*M₀)-2*(L⁻¹*M)/3) =
          (κ/(ρ j n))*(2*Real.pi*M₀-2*M/3) := by
        change _ = (κ/(L*r))*(2*Real.pi*M₀-2*M/3)
        field_simp [hL.ne',hr.ne']
        <;> ring
      have hRaw' : ‖restrictedTorusL2 TorusExterior isClosed_closedBall.measurableSet.compl (Wunit q)‖ ≤
          B*Real.exp ((κ/(ρ j n))*(2*Real.pi*M₀-2*M/3)) := by
        refine hRaw.trans ?_
        rw [hExp]
        exact (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by dsimp only [B]; ring)
      rw [hW]
      exact hComp.trans (pow_le_pow_left₀ (norm_nonneg _) hRaw' 2)
  refine ⟨C,hC,fun j => (hBoth j).mono (fun _ hn => hn.2.2.1),?_⟩
  intro j ε hε
  let M := 3*Real.pi*M₀+(3/κ)*(B/ε+1)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M,hM,(hBoth j).mono fun n hn => ?_⟩
  obtain ⟨hρ,hρ₂,_,hOut⟩ := hn
  have hExp : (κ/(ρ j n))*(2*Real.pi*M₀-2*M/3) ≤ -(B/ε+1) := by
    rw [show 2*Real.pi*M₀-2*M/3 = -(2/κ)*(B/ε+1) by dsimp only [M]; field_simp [hκ.ne']; ring]
    have hRate : 1 ≤ (κ/(ρ j n))*(2/κ) := by
      rw [show (κ/(ρ j n))*(2/κ) = 2/(ρ j n) by field_simp [hκ.ne',hρ.ne'] <;> ring]
      exact (le_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρ₂)
    have hArg : 0 ≤ B/ε+1 := by positivity
    rw [neg_mul,mul_neg,← mul_assoc,neg_le_neg_iff]
    exact le_mul_of_one_le_left hArg hRate
  have hSmall : B*Real.exp (-(B/ε+1)) ≤ ε := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hBE : B/ε ≤ Real.exp (B/ε+1) := by linarith only [Real.add_one_le_exp (B/ε+1)]
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hBE
  have hBound := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hB).trans hSmall
  exact (hOut M hM).trans (pow_le_pow_left₀ (by positivity) hBound 2)

end
end FixedMass

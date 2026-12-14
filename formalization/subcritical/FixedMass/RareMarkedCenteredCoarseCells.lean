import FixedMass.RareMarkedCenteredCellBounds
import FixedMass.RareMarkedCellEnlargement

/-! Coarse-cell estimates for the actual marked response on the selected
geometric scales. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

namespace FixedMass
namespace RareRayleighScales
noncomputable section

local instance rareMarkedCenteredCoarseCellsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_eventually_centeredMarked_probe_coarse_cells_at_stage_radii
    (d : RareRayleighScales) {Ω : Type*} [MeasurableSpace Ω] {m δ α P Q q : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hq : 0 < q) (hq₁ : q < 1)
    (ηstep : ℕ → ℝ) (hηstep : ∀ i, 0 < ηstep i)
    (hLo : ∀ i, P*q^i ≤ ηstep i) (hHi : ∀ i, d.η i ≤ Q*q^i)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (k : RareWeakPDETest) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (ω n))
    ∃ C ≥ 0,
      (∀ j, ∀ᶠ n in atTop, ∀ i ≤ j, ∀ x : Coordinates 4,
        (∫ y in closedBall x (ηstep i), (W (j,n) k.asLp y)^2) ≤ (C*(ηstep i)^2)^2) ∧
      (∀ j ε, 0 < ε → ∃ M ≥ 0, ∀ᶠ n in atTop,
        (∫ y in (closedBall (0 : Coordinates 4) M)ᶜ, (W (j,n) k.asLp y)^2) ≤ ε^2) := by
  intro W
  obtain ⟨C,hC,hFine,hTail⟩ := d.exists_eventually_centeredMarked_probe_cell_and_exterior hm hδ hα U ω hGap k
  let Z := 1+2*Q/P
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨C*Z^2,mul_nonneg hC (sq_nonneg Z),?_,hTail⟩
  intro j
  let ρ (n : ℕ) := d.L n*Real.sqrt (d.τ j n)
  have hρLim : Tendsto ρ atTop (𝓝 (d.η j)) := by
    simpa only [ρ,div_inv_eq_mul,mul_comm] using d.relativeRadius_lim j
  filter_upwards [hFine j,hρLim.eventually_le_const (by linarith only [d.hη₀ j] : d.η j < 2*d.η j)]
    with n hFn hn i hi x
  have hρ : 0 < ρ n := mul_pos (d.hL₀ n).out (Real.sqrt_pos.mpr (d.hτ₀ j n))
  have hRate : ρ n ≤ (2*Q/P)*ηstep i := by
    calc
      _ ≤ 2*d.η j := hn
      _ ≤ 2*(Q*q^j) := mul_le_mul_of_nonneg_left (hHi j) (by norm_num)
      _ ≤ 2*(Q*q^i) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq.le hq₁.le hi) hQ) (by norm_num)
      _ = (2*Q/P)*(P*q^i) := by field_simp [hP.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLo i) (by positivity)
  have hRad : ηstep i+ρ n ≤ Z*ηstep i := by
    refine (add_le_add_left hRate _).trans_eq ?_
    dsimp only [Z]
    ring
  let v := W (j,n) k.asLp
  have hF (y : Coordinates 4) : (∫ z in closedBall y (ρ n),(v z)^2) ≤ C^2*(ρ n)^4 :=
    (hFn y).trans_eq (by ring)
  calc
    _ ≤ C^2*(ηstep i+ρ n)^4 :=
      rareL2_closedBall_mass_le_of_fine_cells v hρ hF x (hηstep i).le
    _ ≤ C^2*(Z*ηstep i)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (hηstep i).le hρ.le) hRad 4) (sq_nonneg C)
    _ = _ := by ring

theorem exists_eventually_centeredMarked_probe_coarse_cells
    (d : RareRayleighScales) {Ω : Type*} [MeasurableSpace Ω] {m δ α P Q q : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hq : 0 < q) (hq₁ : q < 1)
    (hLo : ∀ i, P*q^i ≤ d.η i) (hHi : ∀ i, d.η i ≤ Q*q^i)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (k : RareWeakPDETest) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (ω n))
    ∃ C ≥ 0,
      (∀ j, ∀ᶠ n in atTop, ∀ i ≤ j, ∀ x : Coordinates 4,
        (∫ y in closedBall x (d.η i), (W (j,n) k.asLp y)^2) ≤ (C*(d.η i)^2)^2) ∧
      (∀ j ε, 0 < ε → ∃ M ≥ 0, ∀ᶠ n in atTop,
        (∫ y in (closedBall (0 : Coordinates 4) M)ᶜ, (W (j,n) k.asLp y)^2) ≤ ε^2) :=
  d.exists_eventually_centeredMarked_probe_coarse_cells_at_stage_radii hm hδ hα hP hQ hq hq₁
    d.η d.hη₀ hLo hHi U ω hGap k

end
end RareRayleighScales
end FixedMass

import Critical.ContactQuarterDual

/-! Weighted estimates for quarter-time rows on either side of
the resolvent. The same choice works for every smaller slope. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ}

theorem quarter_rows :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w κ : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      0 < κ → 2*Real.pi*κ ≤ γ/2 → 2*κ/3 ≤ γ/2 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Ω δ),
        y.a = matrixHeat G hG → y.S = w^2 → ∀ x z : UnitTorus,
      ‖Decay.weight (-radial x w κ) (y.quarterVector x)‖ ≤ C/w^4 * Real.exp κ ∧
      ‖Decay.weight (radial x w κ) (y.quarterVector z)‖ ≤
        C/w^4 * Real.exp (-(2*κ/3)*(dist x z/w)) := by
  obtain ⟨M,γ,hM,hγ,hm⟩ := bridge_decay
  obtain ⟨D,hD,hd⟩ := weighted_row hγ (by positivity : 0 ≤ 8*M)
  obtain ⟨η,C,hη,hC,hc⟩ := adjust_bound
  obtain ⟨A,hA,hg⟩ := exists_gauge
  let γ' := min γ (η/(A+1))
  refine ⟨C*D,γ',by positivity,by unfold γ'; positivity,?_⟩
  intro w κ hw hu hp hk h₁ h₂ G hG y ha ht x z
  have h₃ : γ'/2 ≤ γ/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  let v := Real.sqrt (w^2/2)
  have hv : 0 < v := by unfold v; positivity
  have hs : v^2 = w^2/2 := Real.sq_sqrt (by positivity)
  have hl : v ≤ w := (sq_le_sq₀ hv.le hw.le).mp (by rw [hs]; linarith [sq_nonneg w])
  let V := diffRow hG (half_pos y.positive)
  have hvect (a : UnitTorus) : ∀ᵐ u ∂(volume : Measure UnitTorus),
      ‖V a u‖ ≤ 8*M/w^6*Real.exp (-γ*(dist a u/w)) := by
    filter_upwards [diffRow_ae hG (half_pos y.positive) a] with u hu'
    have hh := hm hG hv (hl.trans hu)
      ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)).trans hp) a u
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left (dist_nonneg : 0 ≤ dist a u) hv hl) (neg_nonpos.mpr hγ.le))
    unfold V
    rw [hu',Complex.norm_conj,ht,← hs]
    refine (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_
    rw [show v^6 = (v^2)^3 by ring,hs]
    ring
  let ψ := radial x w κ
  have hL := hd hw x _ (hvect x) (-ψ) κ (radial_left hw hu hk (h₁.trans h₃) x)
  have hR := hd hw z _ (hvect z) ψ _ (radial_right hw hu hk (h₂.trans h₃) x z)
  have hk' : A*κ/w*w ≤ η := by
    have h₄ : κ ≤ η/(A+1) := (show κ ≤ γ' by linarith only [hk,h₂]).trans (min_le_right _ _)
    have h₅ := (le_div_iff₀ (by positivity)).mp h₄
    rw [div_mul_cancel₀ _ hw.ne']
    linarith only [h₅,hk]
  have hT (u : UnitTorusL2) : ‖Decay.weight ψ (adjust y.a y.S u)‖ ≤
      C*‖Decay.weight ψ u‖ := by
    rw [ha,ht]
    exact hc hG (hg x hw hk.le) hw hu hp hk' u
  rw [y.quarter_row hG x ha,y.quarter_row hG z ha]
  constructor
  · exact ((dual_estimate hC (adjust_sym _ y.positive) hT (V x)).trans
      (mul_le_mul_of_nonneg_left hL hC)).trans_eq (by ring)
  · exact ((hT (V z)).trans (mul_le_mul_of_nonneg_left hR hC)).trans_eq (by ring)

end Critical.Trajectory.FirstContact.Contact

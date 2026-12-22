import Critical.RollingGreen

/-! Weighted estimates with unrelated physical and measuring matrices.
The inverse and gap refer to the measurement, the principal part to the sample. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {δ B γ w κ : ℝ}

open Filter Topology HeatSymbol

private theorem measurement_slope {A b M : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hb : 0 < b)
    (hu : 0 ≤ M) (hγ : 0 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min b 1 ∧ (A*κ)^2*M ≤ δ/2/2 ∧
      2*Real.pi*κ ≤ γ/2 ∧ 2*κ/3 ≤ γ/2 := by
  let c := min b 1 / (4*A+1)
  let d := Real.sqrt (δ/2/(2*(A^2*M+1)))
  let e := γ/2/(2*Real.pi+1)
  let κ := min (min c d) e
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have he : 0 < e := by unfold e; positivity
  have hk : 0 < κ := lt_min (lt_min hc hs) he
  have h₀ : κ*(4*A+1) ≤ min b 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ e).trans (min_le_left c d))
  have hl := pow_le_pow_left₀ hk.le ((min_le_left _ e).trans (min_le_right c d)) 2
  rw [show d^2 = δ/2/(2*(A^2*M+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  have h₁ : κ*(2*Real.pi+1) ≤ γ/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ e)
  exact ⟨κ,hk,by linarith only [h₀,hk],by nlinarith only [hm,sq_nonneg κ],
    by linarith only [h₁,hk],by linarith only [h₁,hk,mul_pos Real.pi_pos hk]⟩

variable {Ω : Type} [MeasurableSpace Ω]


theorem weighted_reference (hd : 0 < δ) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ 2*Real.pi*κ ≤ γ/2 ∧ 2*κ/3 ≤ γ/2 ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ) (ω : Ω), y.a = matrixHeat G hG → y.S = w^2 →
        ∀ {H : KineticMatrix} (hH : matrixCube H (1/8)) (R : Operator),
        IsDomainInverse ((matrixHeat H hH).screened y.s (y.b.A ω)) R →
        (∀ x : UnitTorusDomain, δ/2/y.S*‖(x:UnitTorusL2)‖^2 ≤
          (⟪(matrixHeat H hH).screened y.s (y.b.A ω) x,(x:UnitTorusL2)⟫_ℂ).re) →
        Prepared (y.b.V ω) w B → ∀ (z : UnitTorus) (u : UnitTorusL2),
          ‖Decay.weight (radial z w κ) (R u)‖ ≤
            (4/δ*w^2) * ‖Decay.weight (radial z w κ) u‖ := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂,h₃,h₄⟩ := measurement_slope hd hA hb (by positivity : 0 ≤ 6+B+M) hγ
  refine ⟨κ,hκ,h₃,h₄,?_⟩
  intro w hw hu hπ G hG y ω ha ht H hH R hinv hgap hv z u
  let k := A*κ/w
  let ψ := radial z w κ
  have hψ : Gauge ψ k := hg z hw hκ.le
  have hh : 4*k*w ≤ min b 1 := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  have href : y.b.ref.D = (matrixKinetic G hG).D := y.principal.trans (by rw [ha,matrixKinetic_eq_heat])
  rw [← href] at hid
  have hc : Error (y.b.A ω) ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) (y.b.symm ω) (y.b.apply ω)
  have hl : Cost ((matrixHeat H hH).L y.s) ψ (k^2*M) := by
    rw [← y.corr_eq (matrixHeat H hH),ht]
    exact he hH hw hu hπ hψ (hh.trans (min_le_left _ _))
  have hs (x v : UnitTorusL2) :
      ⟪(matrixHeat H hH).L y.s x,v⟫_ℂ = ⟪x,(matrixHeat H hH).L y.s v⟫_ℂ := (matrixHeat H hH).sym_L y.s _ _
  have herr : Error ((matrixHeat H hH).screened y.s (y.b.A ω)) ψ (δ/2/2/w^2) := by
    apply (hc.add hl hs ((matrixHeat H hH).screened_apply y.s (y.b.A ω))).mono
    rw [show 6*k^2+k^2*B+k^2*M = ((A*κ)^2*(6+B+M))/w^2 by unfold k; ring]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  rw [ht] at hgap
  have hi := div_lt_div_of_pos_right (half_lt_self (half_pos hd)) (sq_pos_of_pos hw)
  have hp := Decay.weighted hinv hgap hi hψ.smooth herr u
  rw [show (δ/2/w^2-δ/2/2/w^2)⁻¹ = 4/δ*w^2 by
    rw [← sub_div,show δ/2-δ/2/2 = δ/4 by ring,inv_div]; ring] at hp
  exact hp

end Critical.Trajectory.FirstContact.Contact

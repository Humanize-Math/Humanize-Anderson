import Critical.ContactBridgeVector
import Critical.DecayMatrixCost

/-! The screened inverse propagates a radial exponential weight
whose slope is chosen below the prescribed decay of the outer legs.
The same slope works throughout all frozen intervals. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {δ B γ w κ : ℝ}

private theorem choose_rate {A b M : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hb : 0 < b)
    (hu : 0 ≤ M) (hγ : 0 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min b 1 ∧ (A*κ)^2*M ≤ δ/2 ∧
      2*Real.pi*κ ≤ γ/2 ∧ 2*κ/3 ≤ γ/2 := by
  let c := min b 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*M+1)))
  let e := γ/2/(2*Real.pi+1)
  let κ := min (min c d) e
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have he : 0 < e := by unfold e; positivity
  have hk : 0 < κ := lt_min (lt_min hc hs) he
  have h₀ : κ*(4*A+1) ≤ min b 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ e).trans (min_le_left c d))
  have hl := pow_le_pow_left₀ hk.le ((min_le_left _ e).trans (min_le_right c d)) 2
  rw [show d^2 = δ/(2*(A^2*M+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  have h₁ : κ*(2*Real.pi+1) ≤ γ/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ e)
  exact ⟨κ,hk,by linarith only [h₀,hk],by nlinarith only [hm,sq_nonneg κ],
    by linarith only [h₁,hk],by linarith only [h₁,hk,mul_pos Real.pi_pos hk]⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def WeightedGreen (y : Contact Ω δ) (w κ : ℝ) (ω : Ω) : Prop :=
  ∀ (z : UnitTorus) (u : UnitTorusL2),
    ‖Decay.weight (radial z w κ) (y.G ω u)‖ ≤
      (2/δ*w^2) * ‖Decay.weight (radial z w κ) u‖

theorem weighted_green (hd : 0 < δ) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ κ : ℝ, 0 < κ ∧ 2*Real.pi*κ ≤ γ/2 ∧ 2*κ/3 ≤ γ/2 ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ) (ω : Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w B → y.WeightedGreen w κ ω := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂,h₃,h₄⟩ := choose_rate hd hA hb (by positivity : 0 ≤ 6+B+M) hγ
  refine ⟨κ,hκ,h₃,h₄,?_⟩
  intro w hw hu hπ G hG y ω ha ht hv z u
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
  have heq : y.a.L y.s = Screen.corr (matrixHeat G hG) (w^2) := by
    rw [← ht,← ha,S,HeatSymbol.time,Screen.corr_radius y.a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl : Cost (y.a.L y.s) ψ (k^2*M) := by
    rw [heq]
    exact he hG hw hu hπ hψ (hh.trans (min_le_left _ _))
  have hs (x v : UnitTorusL2) :
      ⟪y.a.L y.s x,v⟫_ℂ = ⟪x,y.a.L y.s v⟫_ℂ := y.a.sym_L y.s _ _
  have herr : Error (y.T ω) ψ (δ/2/w^2) := by
    apply (hc.add hl hs (y.a.screened_apply y.s (y.b.A ω))).mono
    rw [show 6*k^2+k^2*B+k^2*M = ((A*κ)^2*(6+B+M))/w^2 by unfold k; ring]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  have hgap (x : UnitTorusDomain) : δ/w^2 * ‖(x:UnitTorusL2)‖^2 ≤
      (⟪y.T ω x,(x:UnitTorusL2)⟫_ℂ).re := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hw),mul_comm _ (w^2),← ht]
    exact y.gap ω x
  have hi := div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hw)
  have hp := Decay.weighted (y.inverse ω) hgap hi hψ.smooth herr u
  rw [show (δ/w^2-δ/2/w^2)⁻¹ = 2/δ*w^2 by
    rw [← sub_div,show δ-δ/2 = δ/2 by ring,inv_div]; ring] at hp
  exact hp

end Critical.Trajectory.FirstContact.Contact

import Critical.TransitTangentResolve

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


def cost (X : ℝ) :=
  let V := X^2+1
  let L := 1+(8*(1+X^2)+1)
  let U := V + 2*(2*V*L)*V
  2*(2*9*U)*9

theorem cost_pos (X : ℝ) : 0 ≤ cost X := by
  unfold cost
  dsimp only
  positivity

theorem cost_power {X : ℝ} (h : 1 ≤ X) :
    cost X + 1 ≤ 100000 * X^6 := by
  have hh : 1 ≤ X^2 := one_le_pow₀ h
  have hu : X^2 + 1 ≤ 2*X^2 := by linarith only [hh]
  have hv : 1+(8*(1+X^2)+1) ≤ 18*X^2 := by linarith only [hh]
  have ht : X^2 ≤ X^6 := pow_le_pow_right₀ h (by decide)
  have he : cost X + 1 ≤
      2*(2*9*(2*X^2+2*(2*(2*X^2)*(18*X^2))*(2*X^2)))*9 + 1 := by
    unfold cost
    dsimp only
    gcongr
  linarith only [he,ht,hh]

theorem damp_cost {X σ : ℝ} (hx : 1000000 ≤ X) (hσ : 0 < σ) (hu : σ ≤ 1)
    (ht : (σ⁻¹)^2 ≤ X) :
    σ⁻¹ * (8*(1+(cost X+σ)*σ⁻¹)+σ⁻¹) * (cost X+1) ≤ X^15 := by
  have hp := cost_pos X
  have hn : 1 ≤ σ⁻¹ := one_le_inv₀ hσ |>.mpr hu
  have he : σ⁻¹ ≤ (cost X+1)*σ⁻¹ := le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left hp)
  have hh : 8*(1+(cost X+σ)*σ⁻¹)+σ⁻¹ ≤ 17*((cost X+1)*σ⁻¹) := by
    linarith only [he,hn,mul_le_mul_of_nonneg_right hu (inv_pos.mpr hσ).le]
  have hx' : 1 ≤ X := by linarith only [hx]
  have hk : 17*100000^2 ≤ X^2 := by linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
  calc
    _ ≤ σ⁻¹ * (17*((cost X+1)*σ⁻¹)) * (cost X+1) := by gcongr
    _ = 17*(σ⁻¹)^2*(cost X+1)^2 := by ring
    _ ≤ 17*X*(100000*X^6)^2 := by gcongr; exact cost_power hx'
    _ = (17*100000^2)*X^13 := by ring
    _ ≤ X^2*X^13 := by gcongr
    _ = _ := by ring

variable {Y : Type} [MeasurableSpace Y] {β σ X ε : ℝ}

theorem effective_lip {G H : KineticMatrix} (hG : matrixCube G (1/8))
    (hH : matrixCube H (1/8)) (hp : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (d e : Contact Y β) (z : Y) (hd : d.a = matrixHeat G hG)
    (he : e.a = matrixHeat H hH) (hs : d.s = e.s)
    (ht : d.S ≤ β) (hv : ‖d.b.V z‖ ≤ X^2) (hw : ‖e.b.V z‖ ≤ X^2)
    (hdiff : ‖d.b.V z-e.b.V z‖ ≤ ε) (hx : 1000000 ≤ X)
    (hσ : 0 < σ) (hu : σ ≤ 1) (hσ' : (σ⁻¹)^2 ≤ X) :
    ‖d.d.atDamping σ z - e.d.atDamping σ z‖ ≤ X^15*ε := by
  let V := X^2+1
  let L := 1+(8*(1+X^2)+1)
  let U := V + 2*(2*V*L)*V
  have hd' : d.b.ref.D = (matrixKinetic G hG).D := by
    rw [d.principal,hd,matrixKinetic_eq_heat]
  have he' : e.b.ref.D = (matrixKinetic H hH).D := by
    rw [e.principal,he,matrixKinetic_eq_heat]
  have hdr := d.inverse z
  have her := e.inverse z
  rw [Contact.T,hd,hs] at hdr
  rw [Contact.T,he] at her
  have hdg : ‖d.G z‖ ≤ 1 := (d.solve z).choose_spec.2.trans ((div_le_one d.pos).mpr ht)
  have heg : ‖e.G z‖ ≤ 1 := (e.solve z).choose_spec.2.trans ((div_le_one e.pos).mpr
    (by rw [Contact.S,← hs]; exact ht))
  have hg : Pair ε L (d.G z) (e.G z) := by
    have hh := VaryMatrix.inverse_lip hG hH hd' he' hp h hdiff hw hdr her hdg heg
    simp only [one_mul,mul_one] at hh
    exact Pair.fit hdg heg hh hp (by positivity)
  have hp' : Pair ε 9 d.P e.P := by
    rw [Contact.P,Contact.P,hd,he,hs]
    have hv := Pair.fit (heat_norm (matrixHeat G hG) e.s) (heat_norm (matrixHeat H hH) e.s)
      (heat_change hG hH hp h e.s) hp (by norm_num)
    norm_num at hv
    exact hv
  have hv' : Pair ε V (d.b.V z) (e.b.V z) := Pair.fit hv hw
    (hdiff.trans_eq (one_mul ε).symm) hp zero_le_one
  have ha : Pair ε U (d.field z) (e.field z) := hv'.neg.add ((hv'.mul hg).mul hv')
  have hf : Pair ε (cost X) (d.d.V z) (e.d.V z) := by
    rw [potential,potential]
    exact ((hp'.mul ha).mul hp').neg
  have hc := cost_pos X
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (damp_cost hx hσ hu hσ') hp)
  rw [mul_assoc _ (cost X+1) ε]
  exact damp_change hG hH hd' he' (by positivity)
    (fun i j => (h i j).trans (le_mul_of_one_le_left hp (by linarith only [hc])))
    (hf.cost.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp))
    hf.right hσ

end Critical.Shield.Method.Vary.Lens

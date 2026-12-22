import Critical.TransitFreezeOrigin
import Critical.TransitTangentBridge
import Critical.MeterInverse

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 200000


namespace Pin

private theorem product_le {X Y : Operator} {u v : ℝ} (hx : ‖X‖ ≤ u) (hy : ‖Y‖ ≤ v) :
    ‖X * Y‖ ≤ u * v :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem scalar_le {σ X ε : ℝ} (h : 1000000 ≤ X) (hσ : (σ⁻¹)^2 ≤ X)
    (he : 0 ≤ ε) :
    σ⁻¹ * (4*X * (2*(8*(1+X^2*2)+2)*ε)*(4*X))*σ⁻¹ ≤ X^15*ε := by
  have hx : 1 ≤ X := by linarith
  have hv : 2*(8*(1+X^2*2)+2) ≤ 52*X^2 := by nlinarith
  have hu : 0 ≤ X := zero_le_one.trans hx
  calc
    _ = (σ⁻¹)^2 * (4*X)^2 * (2*(8*(1+X^2*2)+2)) * ε := by ring
    _ ≤ X * (4*X)^2 * (52*X^2) * ε := by gcongr
    _ = 832*X^5*ε := by ring
    _ ≤ X*X^5*ε := by gcongr; linarith
    _ = X^6*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) he

variable {Y : Type} [MeasurableSpace Y] {β σ X ε : ℝ}

private theorem outer {a b : Sample Y} (z : Y) {X : ℝ} (hσ : 0 < σ)
    (h : a.ref.D = b.ref.D) (hV : ‖b.V z - a.V z‖ ≤ X) :
    ‖a.atDamping σ z - b.atDamping σ z‖ ≤ σ⁻¹ * X * σ⁻¹ := by
  rw [a.atDamping_sub b σ hσ h z]
  exact product_le (product_le (a.atDamping_norm σ hσ z) hV) (b.atDamping_norm σ hσ z)

private theorem condense {F G H K : Operator} {D E : ℝ}
    (hF : ‖F‖ ≤ D) (hG : ‖G - H‖ ≤ E) :
    ‖-(F * (H-K)*F) - -(F * (G-K)*F)‖ ≤ D * E * D := by
  rw [neg_sub_neg,← sub_mul,← mul_sub,sub_sub_sub_cancel_right]
  exact product_le (product_le hF hG) hF

private theorem factor_bound (s : ℝ) (h : 1/time s ≤ X) : ‖Screen.iso.F s‖ ≤ 4*X := by
  rw [← (exterior_pair Screen.iso s).1]
  have hu : ‖(torusFourierHeat (L := 1) _ (Gauge.Shot.warm_pos (time_pos s)).le : Operator)‖ ≤ 1 :=
    torusFourierHeat_norm_le _ _
  refine (product_le hu (exterior_norm Screen.iso s)).trans ?_
  rw [one_mul]
  exact (show 4/time s = 4*(1/time s) by ring).trans_le
    (mul_le_mul_of_nonneg_left h (by norm_num))

private theorem first_cost {G H : KineticMatrix} (hG : matrixCube G (1/8))
    (hH : matrixCube H (1/8)) (hp : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (d e : Contact Y β) (z : Y) (hd : d.a = matrixHeat G hG)
    (he : e.a = matrixHeat H hH) (hs : d.s = e.s)
    (ht : d.S ≤ β) (hw : ‖e.b.V z‖ ≤ X^2)
    (hdiff : ‖d.b.V z-e.b.V z‖ ≤ ε)
    (ha : Screen.Near d.a β) (hb : Screen.Near e.a β) (hu : β ≤ 1) :
    ‖d.fixedG z - e.fixedG z‖ ≤ 2*(8*(1+X^2*2)+2)*ε := by
  have hd' : d.b.ref.D = (matrixKinetic G hG).D := by
    rw [d.principal,hd,matrixKinetic_eq_heat]
  have he' : e.b.ref.D = (matrixKinetic H hH).D := by
    rw [e.principal,he,matrixKinetic_eq_heat]
  obtain ⟨hR,h₁⟩ := d.fixed_spec ha hu z
  obtain ⟨hQ,h₂⟩ := e.fixed_spec hb hu z
  rw [Contact.fixedOp,hs] at hR
  rw [Contact.fixedOp] at hQ
  have h₃ : d.S/(β/2) ≤ 2 := (div_le_iff₀ (half_pos d.pos)).mpr (by linarith only [ht])
  have heq : d.S = e.S := by rw [Contact.S,Contact.S,hs]
  rw [← heq] at h₂
  exact VaryMatrix.inverse_compare (d := d.b) (e := e.b) (z := z) (s := e.s)
    (R := d.fixedG z) (Q := e.fixedG z) (a := Screen.iso) (b := Screen.iso) (M := X^2) (C := 2)
    hG hH hd' he' hp h hdiff hw (.inl rfl) hR hQ (h₁.trans h₃) (h₂.trans h₃)

private theorem end_ref (d : Contact Y β) (ha : Screen.Near d.a β) (hu : β ≤ 1) :
    (endModel d ha hu).ref.D = free.D := rfl

private theorem end_pot (d : Contact Y β) (ha : Screen.Near d.a β) (hu : β ≤ 1) (z : Y) :
    (endModel d ha hu).V z =
      -(Screen.iso.F d.s * (d.fixedG z - Screen.iso.shortGreen d.s)*Screen.iso.F d.s) := rfl

private theorem final_cost (d e : Contact Y β) (z : Y) (hs : d.s = e.s)
    (hx : 1/d.S ≤ X) (ha : Screen.Near d.a β) (hb : Screen.Near e.a β) (hu : β ≤ 1)
    {E : ℝ} (hg : ‖d.fixedG z - e.fixedG z‖ ≤ E) :
    ‖(endModel e hb hu).V z - (endModel d ha hu).V z‖ ≤ 4*X * E * (4*X) := by
  rw [end_pot e hb hu, end_pot d ha hu, ← hs]
  exact condense (K := Screen.iso.shortGreen d.s) (factor_bound d.s hx) hg

theorem seen_lip {G H : KineticMatrix} (hG : matrixCube G (1/8))
    (hH : matrixCube H (1/8)) (hp : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (d e : Contact Y β) (z : Y) (hd : d.a = matrixHeat G hG)
    (he : e.a = matrixHeat H hH) (hs : d.s = e.s)
    (ht : d.S ≤ β) (hx' : 1/d.S ≤ X) (hw : ‖e.b.V z‖ ≤ X^2)
    (hdiff : ‖d.b.V z-e.b.V z‖ ≤ ε) (hx : 1000000 ≤ X)
    (hσ : 0 < σ) (hσ' : (σ⁻¹)^2 ≤ X)
    (ha : Screen.Near d.a β) (hb : Screen.Near e.a β) (hu : β ≤ 1) :
    ‖(endModel d ha hu).atDamping σ z - (endModel e hb hu).atDamping σ z‖ ≤ X^15*ε := by
  have hG' := first_cost hG hH hp h d e z hd he hs ht hw hdiff ha hb hu
  have hr := (end_ref d ha hu).trans (end_ref e hb hu).symm
  have hv := final_cost d e z hs hx' ha hb hu hG'
  exact (outer (a := endModel d ha hu) (b := endModel e hb hu) z hσ hr hv).trans
    (scalar_le hx hσ' hp)

end Pin
end Critical.Shield.Method.Vary.Lens

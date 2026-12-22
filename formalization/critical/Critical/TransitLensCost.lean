import Critical.TransitLensHeat
import Critical.TransitLensDamp
import Critical.ContactFrozen

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


structure Pair (ε M : ℝ) (X Y : Operator) : Prop where
  left : ‖X‖ ≤ M
  right : ‖Y‖ ≤ M
  cost : ‖X-Y‖ ≤ M*ε

namespace Pair
variable {ε M K : ℝ} {X Y S T : Operator}

theorem fit (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (h : ‖X-Y‖ ≤ K*ε)
    (hp : 0 ≤ ε) (hk : 0 ≤ K) : Pair ε (M+K) X Y :=
  ⟨hX.trans (le_add_of_nonneg_right hk),hY.trans (le_add_of_nonneg_right hk),
    h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      ((norm_nonneg _).trans hX)) hp)⟩

theorem neg (a : Pair ε M X Y) : Pair ε M (-X) (-Y) :=
  ⟨by rw [norm_neg]; exact a.left,by rw [norm_neg]; exact a.right,
    by rw [neg_sub_neg,norm_sub_rev]; exact a.cost⟩

theorem add (a : Pair ε M X Y) (b : Pair ε K S T) : Pair ε (M+K) (X+S) (Y+T) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add a.left b.left),
    (norm_add_le _ _).trans (add_le_add a.right b.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add a.cost b.cost)

theorem mul (a : Pair ε M X Y) (b : Pair ε K S T) : Pair ε (2*M*K) (X*S) (Y*T) := by
  have hm := (norm_nonneg _).trans a.left
  have hk := (norm_nonneg _).trans b.left
  have hm' : M ≤ 2*M := by linarith only [hm]
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul (a.left.trans hm') b.left
      (norm_nonneg _) (by positivity)),
    (norm_mul_le _ _).trans (mul_le_mul (a.right.trans hm') b.right
      (norm_nonneg _) (by positivity)),?_⟩
  have hmk := (norm_nonneg _).trans a.cost
  rw [show X*S-Y*T = (X-Y)*S + Y*(S-T) by rw [sub_mul,mul_sub];abel]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_mul_le _ _).trans (mul_le_mul a.cost b.left (norm_nonneg _) hmk))
      ((norm_mul_le _ _).trans (mul_le_mul a.right b.cost (norm_nonneg _) hm)))).trans_eq
    (by ring)
end Pair

variable {Y : Type} [MeasurableSpace Y] {β M σ : ℝ}

theorem potential (y : Contact Y β) (z : Y) :
    y.d.V z = -(y.P * y.field z * y.P) := by
  have he : y.G z - y.a.shortGreen y.s = y.a.shortGreen y.s * y.field z * y.a.shortGreen y.s :=
    Contact.screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  obtain ⟨hl,hr⟩ := Contact.outer_legs y.a y.s
  change -(y.a.F y.s * (y.G z - y.a.shortGreen y.s) * y.a.F y.s) = _
  rw [he,← mul_assoc,← mul_assoc,hl,mul_assoc _ (y.a.shortGreen y.s) _,hr]
  rfl

theorem effective_change (hβ : 0 < β) (hm : 0 ≤ M) (s : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G H : KineticMatrix} (hG : matrixCube G (1/8))
      (hH : matrixCube H (1/8)) {ε : ℝ}, 0 ≤ ε → (∀ i j, |G i j - H i j| ≤ ε) →
      ∀ (d e : Contact Y β) (z : Y), d.a = matrixHeat G hG → e.a = matrixHeat H hH →
      d.s = s → e.s = s → ‖d.b.V z‖ ≤ M → ‖e.b.V z‖ ≤ M → ‖d.b.V z-e.b.V z‖ ≤ ε →
      ‖d.d.atDamping σ z - e.d.atDamping σ z‖ ≤ C*ε := by
  let T := time s / β
  let K := T*(8*(1+M*T)+T)
  let V := M+1
  let L := T+K
  let U := V + 2*(2*V*L)*V
  let F := 2*(2*9*U)*9
  have ht := (div_pos (time_pos s) hβ).le
  have hk : 0 ≤ K := by unfold K T; positivity
  have hh : 0 ≤ F := by unfold F U V L T; positivity
  refine ⟨σ⁻¹*(8*(1+(F+σ)*σ⁻¹)+σ⁻¹)*(F+1),by positivity,?_⟩
  intro G H hG hH ε hp h d e z hd he hs ht' hv hw hdiff
  have hd' : d.b.ref.D = (matrixKinetic G hG).D := by
    rw [d.principal,hd,matrixKinetic_eq_heat]
  have he' : e.b.ref.D = (matrixKinetic H hH).D := by
    rw [e.principal,he,matrixKinetic_eq_heat]
  have hdr := d.inverse z
  have her := e.inverse z
  rw [Contact.T,hd,hs] at hdr
  rw [Contact.T,he,ht'] at her
  have hdg : ‖d.G z‖ ≤ T := by
    unfold T
    rw [← hs]
    exact (d.solve z).choose_spec.2
  have heg : ‖e.G z‖ ≤ T := by
    unfold T
    rw [← ht']
    exact (e.solve z).choose_spec.2
  have hg : Pair ε L (d.G z) (e.G z) := Pair.fit hdg heg
    (VaryMatrix.inverse_lip hG hH hd' he' hp h hdiff hw hdr her hdg heg) hp hk
  have hp' : Pair ε 9 d.P e.P := by
    rw [Contact.P,Contact.P,hd,he,hs,ht']
    have hv := Pair.fit (heat_norm (matrixHeat G hG) s) (heat_norm (matrixHeat H hH) s)
      (heat_change hG hH hp h s) hp (by norm_num)
    norm_num at hv
    exact hv
  have hv' : Pair ε V (d.b.V z) (e.b.V z) := Pair.fit hv hw
    (hdiff.trans_eq (one_mul ε).symm) hp zero_le_one
  have ha : Pair ε U (d.field z) (e.field z) := hv'.neg.add ((hv'.mul hg).mul hv')
  have hf : Pair ε F (d.d.V z) (e.d.V z) := by
    rw [potential,potential]
    exact ((hp'.mul ha).mul hp').neg
  rw [mul_assoc _ (F+1) ε]
  exact damp_change hG hH hd' he' (by positivity)
    (fun i j => (h i j).trans (le_mul_of_one_le_left hp (by linarith only [hh])))
    (hf.cost.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp))
    hf.right hσ

end Critical.Shield.Method.Vary.Lens

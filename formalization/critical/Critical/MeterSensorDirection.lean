import Critical.TangentSlotMerged
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance sensorJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "U" => UnitTorusDomain
local notation "H" => UnitTorusL2
variable {r s B E P : ℝ} {x y : UnitTorus} {Q : KineticMatrix}
    {u v : U} {f g : H}

open Trajectory Trajectory.Body Method.Vary

private theorem rescale_direction (a : Body) {t : ℝ}
    (hQ : matrixCube (G (t • a)) (1/8)) (hI : matrixCube 1 (1/8)) (u : U) :
    (t:ℂ) • kineticJet a u = (matrixKinetic (G (t • a)) hQ).D u -
      (matrixKinetic 1 hI).D u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  have e : matrixSymbol (G (t • a)) k - matrixSymbol 1 k =
      t*(matrixSymbol (G a) k - matrixSymbol 1 k) := by
    simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [G,Matrix.of_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]

/-- Off-diagonal decay for a signed anisotropic kinetic derivative.
Both matrix forms used in the estimate are uniformly elliptic. -/
theorem relative_jet (a : Body) (hr : 0 < r) (hr' : 9*(256*r) ≤ 1)
    (hp : 1 ≤ P) (hE : E ≤ 1) (hu : ‖(u:H)‖ ≤ P)
    (hu' : 2*‖torusFreeGenerator 1 u‖ ≤ P) (hv' : 2*‖torusFreeGenerator 1 v‖ ≤ P)
    (hf : Alarm.Inside f x r) (hg : Alarm.Inside g y r)
    (ht : ‖(u:H)-f‖ ≤ E) (hs : ‖(v:H)-g‖ ≤ E)
    (hd : 32769*r < dist x y) :
    ‖⟪kineticJet a u,(v:H)⟫_ℂ‖ ≤
      16*‖kinetic a‖*ringCost r P E := by
  rcases (norm_nonneg (kinetic a)).eq_or_lt with hz | hz
  · have hzero : kineticJet a u = 0 := norm_le_zero_iff.mp
      ((kineticJet_bound a u).trans (by rw [←hz];simp))
    simp [hzero,← hz]
  let t := (8*‖kinetic a‖)⁻¹
  have ht' : 0 < t := by unfold t;positivity
  have hI : matrixCube 1 (1/8) := by intro i j;rw [sub_self,abs_zero];norm_num
  have hQ : matrixCube (G (t • a)) (1/8) := by
    apply cube
    rw [map_smul,norm_smul,Real.norm_of_nonneg ht'.le]
    unfold t
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have he : ‖⟪(t:ℂ) • kineticJet a u,(v:H)⟫_ℂ‖ ≤ ringCost r P E + ringCost r P E := by
    rw [rescale_direction a hQ hI,inner_sub_left]
    exact (norm_sub_le _ _).trans (add_le_add (far_form hQ hr hr' hp hE hu hu' hv' hf hg ht hs hd)
      (far_form hI hr hr' hp hE hu hu' hv' hf hg ht hs hd))
  rw [inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht'.le,
    show t = (8*‖kinetic a‖)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

end Critical.Shield.Rings

namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance sensorSlotsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm



open Rings

variable {E P : ℝ} {x y : UnitTorus} {z z' : Z} {f g : H}

variable {a}

theorem relative_far (v : State) (T : Op) (hr : 0 < r) (hu : 9*(256*r) ≤ 1)
    (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hf : SlotSide a z f x r P E) (hg : SlotSide a z g y r P E)
    (hd : 32769*r < dist x y)
    (hT : ∀ u v : UnitTorusDomain, Alarm.Inside (u:H) x r →
      Alarm.Inside (v:H) y r → ⟪(u:H),T (v:H)⟫_ℂ = 0) :
    ‖slotOutput a z v T f g‖ ≤
      16*ringCost r P E*(‖kinetic v‖+‖T‖) := by
  obtain ⟨u,hu',hv'⟩ := hf.tail
  obtain ⟨w,hw',hw⟩ := hg.tail
  have hh : ‖⟪a.G z f,kineticJet v (lift a z g)⟫_ℂ‖ ≤ 16*‖kinetic v‖*ringCost r P E := by
    rw [← inner_conj_symm, RCLike.norm_conj]
    exact relative_jet (u:=lift a z g) (v:=lift a z f) (f:=(w:H)) (g:=(u:H)) v hr hu hp he hg.main hg.graph hf.graph hw' hu' hw hv'
      (by rw [dist_comm]; exact hd)
  have h₁ := pivot_pair T (zero_le_one.trans hp) hE (he.trans hp)
    hf.main hg.main hv' hw (hT u w hu' hw')
  have hn := zero_le_one.trans hp
  have h₂ : 3*P*E ≤ 16*ringCost r P E := by
    unfold ringCost
    linarith only [mul_nonneg hn hE,show 0 ≤ (24*ringGain^2/r^2+1)*P^2*Real.sqrt E by positivity]
  change ‖⟪a.G z f,kineticJet v (lift a z g) + T (a.G z g)⟫_ℂ‖ ≤ _
  rw [inner_add_right]
  exact (norm_add_le _ _).trans ((add_le_add hh
    (h₁.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))).trans_eq (by ring))

local notation "Y" => UnitTorusDomain

theorem relative_slots (v : State) (T U : Op) (hr : 0 < r) (hu : 9*(256*r) ≤ 1)
    (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1) (hr' : (r^2)⁻¹ ≤ P) (hc : ringGain ≤ P)
    (hf : SlotSide a z f x r P E) (hg : SlotSide a z g y r P E)
    (hf' : SlotSide a z' f x r P E) (hg' : SlotSide a z' g y r P E)
    (ha : ‖a.b.V z‖ ≤ P) (hb : ‖a.b.V z'‖ ≤ P) (hG : ‖a.G z'‖ ≤ P)
    (ht : a.S⁻¹ ≤ P)
    (hV : dist x y ≤ 32769*r → ∀ u : Y, Alarm.Inside (u:H) x r ∨ Alarm.Inside (u:H) y r →
      a.b.V z' (u:H) = a.b.V z (u:H))
    (hT : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),U (w:H)⟫_ℂ = ⟪(u:H),T (w:H)⟫_ℂ)
    (hL : 32769*r < dist x y → ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖slotOutput a z' v U f g-slotOutput a z v T f g‖ ≤
      1024*P^11*Real.sqrt E*(‖kinetic v‖ + (‖U‖+‖T‖)) := by
  have hn := zero_le_one.trans hp
  by_cases hd : dist x y ≤ 32769*r
  · refine (slot_near v T U hp hE he hf hg ha hb hG ht (hV hd) hT).trans ?_
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (Real.le_sqrt_of_sq_le (by nlinarith only [he,hE])) hE (by positivity))
      le_rfl (by positivity) (by positivity)
  have hd' := lt_of_not_ge hd
  have hL' := hL hd'
  have h₁ := relative_far v T hr hu hp hE he hf hg hd' hL'
  have h₂ := relative_far v U hr hu hp hE he hf' hg' hd'
    (fun u w hu hw => (hT u w hu hw).trans (hL' u w hu hw))
  have hs : 16*ringCost r P E ≤ 512*P^11*Real.sqrt E := by
    refine (mul_le_mul_of_nonneg_left (ring_cost hp hE he hr' hc) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_right₀ hp (by decide : 5 ≤ 11),pow_nonneg hn 5]) (by positivity)
  have ht' : 0 ≤ 512*P^11*Real.sqrt E := by positivity
  refine (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
  conv_rhs => rw [show 1024*P^11 = 512*P^11+512*P^11 by ring,add_mul,add_mul]
  exact add_le_add (mul_le_mul hs
    (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _))) (by positivity) ht')
    (mul_le_mul hs (add_le_add le_rfl (le_add_of_nonneg_left (norm_nonneg _)))
      (by positivity) ht')

end Critical.Shield.Method.Vary.Gauge.Shot

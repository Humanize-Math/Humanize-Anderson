import PaperAlignment.OperatorDamping
import Critical.CollarPair
import Critical.CollarResidual

/-! Estimates for a local commutator source together with a global tail
from a bounded, possibly nonlocal, dissipative perturbation. -/
noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {A B T : Hamiltonian} {P R S : UnitTorusOperator} {t C L M H ρ : ℝ}
  {f k : UnitTorusL2}

def X (d : Zone A P t C) (ρ : ℝ) (u : UnitTorusDomain) :=
  d.X u + (t*ρ)*‖(u:UnitTorusL2)‖

def Source (d : Zone A P t C) (ρ : ℝ) (f : UnitTorusL2) (L : ℝ) : Prop :=
  ∀ u : UnitTorusDomain,
    t*‖⟪f,(u:UnitTorusL2)⟫_ℂ‖ ≤ L*X d ρ u ∧
    t*‖⟪f,(d.cut (d.cut u):UnitTorusL2)⟫_ℂ‖ ≤ L*X d ρ u

theorem cut_le (d : Zone A P t C) (hp : ‖P‖ ≤ 1) (u : UnitTorusDomain) :
    ‖(d.cut (d.cut u):UnitTorusL2)‖ ≤ ‖(u:UnitTorusL2)‖ := by
  have hh (z : UnitTorusDomain) : ‖(d.cut z:UnitTorusL2)‖ ≤ ‖(z:UnitTorusL2)‖ :=
    (d.bound z).trans ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
  exact (hh _).trans (hh u)

theorem source_add (d : Zone A P t C) (ht : 0 < t) (hp : ‖P‖ ≤ 1)
    (hf : d.Source f L) (hk : ‖k‖ ≤ ρ*L) :
    Source d ρ (f+k) L := by
  intro u
  have hh (z : UnitTorusL2) (hz : ‖z‖ ≤ ‖(u:UnitTorusL2)‖)
      (hf' : t*‖⟪f,z⟫_ℂ‖ ≤ L*d.X u) :
      t*‖⟪f+k,z⟫_ℂ‖ ≤ L*X d ρ u := by
    rw [inner_add_left]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans ?_
    rw [mul_add,X,mul_add]
    refine add_le_add hf' ?_
    exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul hk hz (norm_nonneg _) ((norm_nonneg _).trans hk))) ht.le).trans_eq (by ring)
  exact ⟨hh _ le_rfl (hf u).1,hh _ (cut_le d hp u) (hf u).2⟩

/-- Energy comparison with the unshifted operator A on the same domain.
This formulation handles both signs of the imaginary part. -/
structure Perturbation (A T : Hamiltonian) (ρ H : ℝ) : Prop where
  diff : ∀ u : UnitTorusDomain, ‖T u-A u‖ ≤ ρ*‖(u:UnitTorusL2)‖
  im : ∀ u : UnitTorusDomain,
    ρ * ‖(u:UnitTorusL2)‖^2 ≤ H * |(⟪T u,(u:UnitTorusL2)⟫_ℂ).im|

structure Bounds (t C ρ H : ℝ) (P : UnitTorusOperator) : Prop where
  ht : 0 < t
  hc : 0 ≤ C
  hp : ‖P‖ ≤ 1
  hr : 0 ≤ ρ
  scale : t*ρ ≤ 3
  hH : 1 ≤ H

private theorem close {x y U r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ U)
    (hl : 0 ≤ L) (hc : 0 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 3) (hh : 1 ≤ H)
    (hu' : r*U^2 ≤ H*L*(x+y+r*U))
    (hx' : x^2 ≤ L*(x+y+r*U)+r*U^2+C*y^2) :
    x+y+r*U ≤ 15*H*L + 3*(C+1)*y := by
  let z := x+y+r*U
  have hz : y ≤ z := by unfold z; linarith only [hx,mul_nonneg hr hu]
  have hn := hy.trans hz
  have h₁ : x^2 ≤ 2*H*L*z + C*y^2 := by
    have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg hl hn)
    unfold z at hh' ⊢
    linarith only [hx',hu',hh']
  have h₂ : (r*U)^2 ≤ 3*H*L*z := by
    calc
      _ = r*(r*U^2) := by ring
      _ ≤ 3*(H*L*z) := mul_le_mul hr' hu' (by positivity) (by norm_num)
      _ = _ := by ring
  have h₃ : z^2 ≤ (15*H*L + 3*(C+1)*y)*z := by
    have h₄ : z^2 ≤ 3*(x^2 + y^2 + (r*U)^2) := by
      unfold z
      nlinarith only [sq_nonneg (x-y),sq_nonneg (x-r*U),sq_nonneg (y-r*U)]
    have h₅ := mul_le_mul_of_nonneg_left hz (show 0 ≤ (C+1)*y by positivity)
    linarith only [h₁,h₂,h₄,h₅]
  rcases hn.eq_or_lt with he|he
  · have hH := zero_le_one.trans hh
    change z ≤ _
    rw [← he]; positivity
  rw [sq] at h₃
  exact le_of_mul_le_mul_right h₃ he

theorem estimate (d : Zone A P t C) (b : Bounds t C ρ H P)
    (p : Perturbation A T ρ H) (hl : 0 ≤ L) (hf : Source d ρ f L)
    {u : UnitTorusDomain} (hu : T u = f) :
    X d ρ u ≤ 15*H*L + 3*(C+1)*‖P u‖ := by
  have ht := b.ht
  have hr := b.hr
  have hh := zero_le_one.trans b.hH
  have hc := b.hc
  have hi := p.im u
  rw [hu] at hi
  have hi' : t*ρ*‖(u:UnitTorusL2)‖^2 ≤ H*L*X d ρ u := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi ht.le).trans ?_
    rw [mul_left_comm t H, mul_assoc H]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) ht.le).trans (hf u).1) hh
  refine close (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) hl hc
    (mul_nonneg ht.le hr) b.scale b.hH hi' ?_
  let z := (d.cut (d.cut u) : UnitTorusL2)
  have he : (⟪A u,z⟫_ℂ).re ≤ ‖⟪f,z⟫_ℂ‖ + ρ * ‖(u:UnitTorusL2)‖^2 := by
    have hb := p.diff u
    rw [hu] at hb
    refine (Complex.re_le_norm _).trans ?_
    calc
      _ = ‖⟪f,z⟫_ℂ - ⟪f-A u,z⟫_ℂ‖ := by rw [← inner_sub_left,sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_inner_le_norm _ _).trans
        ((mul_le_mul hb (cut_le d b.hp u) (norm_nonneg _) ((norm_nonneg _).trans hb)).trans_eq (by ring))))
  change Real.sqrt (energy A t (d.cut u)) ^ 2 ≤ L*X d ρ u + _ + _
  rcases le_total 0 (energy A t (d.cut u)) with he'|he'
  · rw [Real.sq_sqrt he']
    refine (d.ims u).trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_left he ht.le).trans ?_
    rw [mul_add, ← mul_assoc t ρ]
    exact add_le_add (hf u).2 le_rfl
  · rw [Real.sqrt_eq_zero_of_nonpos he',zero_pow (by decide : 2 ≠ 0)]
    unfold X Zone.X
    positivity

end Critical.Collar.General

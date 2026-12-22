import Critical.CollarBands

/-! Exact support of the commutator. Split the discarded part of
the test into an inner and an outer piece using the same transition. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {q : Radius} {k : ℝ} (p r : Shape k)

def Switch (p : Shape k) (q : Radius) : Prop :=
  (∀ x, q x < 3 → p.θ x = 0) ∧ (∀ x, 4 < q x → p.θ x = 1)

def Band (p : Shape k) (q : Radius) : Prop :=
  ∀ x, 2 ≤ q x → q x ≤ 5 → p.θ x = 1

theorem Shape.sub (p : Shape k) (u v : UnitTorusDomain) :
    p.cut (u-v) = p.cut u-p.cut v := by
  apply Subtype.ext
  exact map_sub (torusMultiplication (complexify p.θ)) (u:UnitTorusL2) v

variable {p r}

theorem band_split (hp : Switch p q) (hr : Band r q) (z : UnitTorusDomain) :
    let v := z-r.cut z
    Low q 2 (v-p.cut v:UnitTorusDomain) ∧ High q 5 (p.cut v) := by
  intro v
  constructor
  · filter_upwards [p.remainder v,r.remainder z] with x he hf hx
    rw [he]
    rcases le_or_gt (q x) 5 with hh|hh
    · have h₀ : (v:UnitTorusL2) x = 0 := by
        rw [show (v:UnitTorusL2) x = _ from hf,hr x hx.le hh,Complex.ofReal_one,sub_self,zero_mul]
      rw [h₀,mul_zero]
    · rw [hp.2 x (by linarith),Complex.ofReal_one,sub_self,zero_mul]
  · filter_upwards [p.ae v,r.remainder z] with x he hf hx
    rw [he]
    rcases le_or_gt 2 (q x) with hh|hh
    · rw [show (v:UnitTorusL2) x = _ from hf,hr x hh hx.le,Complex.ofReal_one,sub_self,
        zero_mul,mul_zero]
    · rw [hp.1 x (by linarith),Complex.ofReal_zero,zero_mul]

theorem local_comm (hp : Switch p q) (hr : Band r q) (hs : Positive A)
    (hi : Separate A q 2 3) (ho : Separate A q 4 5)
    (u z : UnitTorusDomain) : comm A p.cut u z = comm A p.cut u (r.cut z) := by
  let v := z-r.cut z
  obtain ⟨hl,hh⟩ := band_split hp hr z
  have ha := hi (v-p.cut v) (p.cut u) hl (p.high hp.1 u)
  rw [hs.symm,← inner_conj_symm] at ha
  have hi' := congrArg (starRingEnd ℂ) ha
  rw [starRingEnd_self_apply,map_zero,Submodule.coe_sub,inner_sub_right] at hi'
  have he := ho (u-p.cut u) (p.cut v) (p.low_diff hp.2 u) hh
  rw [map_sub,inner_sub_left] at he
  have h₀ : comm A p.cut u v = 0 := by
    exact sub_eq_zero.mpr ((sub_eq_zero.mp he).trans (sub_eq_zero.mp hi').symm)
  unfold v comm at h₀
  rw [p.sub,Submodule.coe_sub,Submodule.coe_sub,inner_sub_right,inner_sub_right] at h₀
  unfold comm
  linear_combination h₀

end Critical.Collar

import Critical.CollarSupport

/-! Compactness of the collar keeps its IMS defect local. This
requires only one further unit of separation in the radius coordinate. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {q : Radius} {a b k : ℝ} {p r : Shape k}

theorem Separate.shift (h : Separate A q a b) (hb : a < b) (t : ℝ) :
    Separate (boost A t) q a b := by
  intro u v hu hv
  have he : ⟪(u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu,hv] with x hx hy
    rcases lt_or_ge a (q x) with h'|h'
    · simp [hx h']
    · simp [hy (h'.trans_lt hb)]
  rw [boost,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    Submodule.subtype_apply,inner_add_left,inner_smul_left,inner_smul_left,h u v hu hv,he,
    mul_zero,mul_zero,add_zero]

theorem on_plateau (hp : ∀ x, 6 < q x → p.θ x = 0)
    (hr : ∀ x, q x < 7 → r.θ x = 1) (hs : Separate A q 6 7) (u v : UnitTorusDomain) :
    ⟪(r.cut u:UnitTorusL2),A (p.cut v)⟫_ℂ = ⟪(u:UnitTorusL2),A (p.cut v)⟫_ℂ := by
  have he := hs _ _ (p.low hp v) (r.high_diff hr u)
  rw [Submodule.coe_sub,inner_sub_right] at he
  rw [← inner_conj_symm,← inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2) _,sub_eq_zero.mp he]

theorem square_sum (p r : Shape k) (h : ∀ x, p.θ x^2 + r.θ x^2 = 1) (u : UnitTorusDomain) :
    p.cut (p.cut u) + r.cut (r.cut u) = u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [p.ae (p.cut u),r.ae (r.cut u),p.ae u,r.ae u,
    Lp.coeFn_add (p.cut (p.cut u):UnitTorusL2) (r.cut (r.cut u):UnitTorusL2)] with x he hf hg hh hi
  rw [Submodule.coe_add,hi,Pi.add_apply,he,hf,hg,hh,← mul_assoc,← mul_assoc,← add_mul,← sq,
    ← sq,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,h,Complex.ofReal_one,one_mul]

end Critical.Collar

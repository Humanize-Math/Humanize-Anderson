import Critical.CollarAveraged
import Critical.CollarBridge
import Critical.CollarSources

/-! The entire deterministic boundary comparison is performed with
one set of unshifted cutoffs. The refreshed solution is independent
of both the sign of the insertion and the displacement. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {K U : ℝ} (r : Geometry (c.A ω) P t C K)
  (hb : r.Same (b.A ω)) (hb' : r.Same (b'.A ω))

theorem reverse_base {σ : ℝ} (hs : 0 < σ) :
    IsDomainInverse (base c ω (-σ)) (c.atDamping σ ω).adjoint := by
  have hd : Dual (base c ω σ) (base c ω (-σ)) := by
    intro u v
    simp only [base,LinearMap.sub_apply,LinearMap.smul_apply,Submodule.subtype_apply,
      inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,c.symmetric ω]
    ring
  have hh := negative c ω hs
  suffices (c.atDamping σ ω).adjoint = c.atDamping (-σ) ω by rwa [this]
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hd.inverse (base_inverse c ω hs) hh g f

theorem scalar_diag (σ : ℝ) (u : UnitTorusDomain) :
    diag (boost (c.A ω) t) u = energy (base c ω σ) t u := by
  rw [boost_diag,scalar_energy]

include hb hb'

theorem transition {x g σ : ℝ}
    (ht : 0 < t) (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : ‖P‖ ≤ 1) (hu : t ≤ U)
    (hs : 0 < σ) (hg : 0 < g) (hg₁ : g ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h₀ : Positive (boost (c.A ω) t))
    (hr : ‖P*c.atDamping σ ω‖ ≤ U) (hr' : ‖P*(c.atDamping σ ω).adjoint‖ ≤ U) :
    Nonempty (Data b b' ω P g t σ C (charge C K U) x) := by
  let a := g/t
  have ha := mul_nonneg hx.1 (div_nonneg hg.le ht.le)
  have he : t*(x*a) ≤ 1 := by
    rw [show t*(x*a) = x*g by unfold a; field_simp]
    exact (mul_le_of_le_one_left hg.le hx.2).trans hg₁
  let d := actual b c ω r hb a σ x
  let d' := actual b' c ω r hb' a σ x
  let e := actual b c ω r hb a (-σ) x
  let e' := actual b' c ω r hb' a (-σ) x
  have h := signs b ω P a σ x
  have h' := signs b' ω P a σ x
  refine ⟨⟨d,e,d',e',rfl,rfl,?_,?_⟩⟩
  · exact controls (referenceZone c ω r σ) d e d' e'
      (agrees b c ω r hb a σ x hp he h₀) (agrees b' c ω r hb' a σ x hp he h₀)
      (scalar_diag c ω σ) rfl rfl h h' rfl rfl ht hc hk ha he hu hp (base_inverse c ω hs) hr
  · exact controls (referenceZone c ω r (-σ)) e d e' d'
      (agrees b c ω r hb a (-σ) x hp he h₀) (agrees b' c ω r hb' a (-σ) x hp he h₀)
      (scalar_diag c ω (-σ)) rfl rfl h.flip h'.flip rfl rfl ht hc hk ha he hu hp
      (reverse_base c ω hs) hr'

end Critical.Collar

import Critical.NodeForcing
import Critical.NodePerturb

/-! Single displaced node, measured against the refreshed solution.
Only norms on the plateau enter the right hand side. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b c : Sample Z) (ω : Z)
  {K U σ a x H : ℝ} {T W : UnitTorusOperator}

structure Data (c : Sample Z) (ω : Z) (P : UnitTorusOperator) (t σ U : ℝ) where
  u : UnitTorusDomain
  v : UnitTorusDomain
  uSize : ‖P u‖ ≤ U
  vSize : ‖P v‖ ≤ U
  uInput : t*‖P (base c ω σ u)‖ ≤ U
  vInput : t*‖P (base c ω (-σ) v)‖ ≤ U

theorem one (r : Geometry (c.A ω) P t C K) (hr : Flat r)
    (hb : r.Same (b.A ω)) (y : Data c ω P t σ U)
    (ht : 0 < t) (hs : 0 < σ) (hu : t*σ ≤ 1) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hp : ‖P‖ ≤ 1) (hP : P.adjoint = P)
    (ha : 0 < a) (hx : 0 ≤ x*a) (hm : t*(x*a) ≤ 1)
    (hg : Positive (boost (c.A ω) t))
    (hi : IsDomainInverse (drive (pencil b ω P a σ x) W) T)
    (hn : ‖T‖ ≤ σ⁻¹) (hH : 1 + ‖W‖*σ⁻¹ ≤ H) :
    let V := drive (base c ω (-σ)) W.adjoint y.v - drive (pencil b ω P a (-σ) x) W.adjoint (r.ext y.v)
    let F := drive (base c ω σ) W y.u - drive (pencil b ω P a σ x) W (r.ext y.u)
    let q := localNorm P (LocalAverage.inverse b ω P a σ x) t
    t*‖⟪V,T F⟫_ℂ‖ ≤ (1+8*H^2)*(Collar.charge C K U * Collar.charge C K U *
      factor C (factor C q)) := by
  intro V F q
  let d := actual b c ω r hb a σ x
  let e := actual b c ω r hb a (-σ) x
  have hh := (spec b ω P ha hs (Complex.ofReal_im x).ge).1
  have hU := (norm_nonneg _).trans y.uSize
  have hL : U ≤ Collar.charge C K U := by
    unfold Collar.charge
    exact le_mul_of_one_le_left hU (by
      have hh' : 0 ≤ 2*K*Real.sqrt (1+C) := by positivity
      linarith only [hh'])
  refine controlled (M := base c ω σ) (N := base c ω (-σ)) r.ext y.u y.v d e ht hs hu hc (hU.trans hL) (signs b ω P _ σ x)
    hh (mirror b ω P x ha hs) rfl ?_ ?_ (scalar b ω P a σ x) (update hh hi hn hH)
    (((agrees b c ω r hb a σ x hp hm hg).inside _).trans (y.uSize.trans hL))
    (((agrees b c ω r hb a σ x hp hm hg).inside _).trans (y.vSize.trans hL))
  · exact forcing_local (referenceZone c ω r σ) d (agrees b c ω r hb a σ x hp hm hg)
      (scalar_diag c ω σ) rfl ht hc hk hx hm hp hP hr.cut hr.inside y.u y.uSize y.uInput
  · exact forcing_local (referenceZone c ω r (-σ)) e (agrees b c ω r hb a (-σ) x hp hm hg)
      (scalar_diag c ω (-σ)) rfl ht hc hk hx hm hp hP hr.cut hr.inside y.v y.vSize y.vInput

end Critical.Collar.Node

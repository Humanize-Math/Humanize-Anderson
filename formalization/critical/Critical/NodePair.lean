import Critical.NodeSingle

/-! Cancel the exterior exactly before bounding the two terms.
All large nonlocal effects are confined to the factor involving H. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {K U σ a x H : ℝ} {T T' W : UnitTorusOperator}

theorem outside (r : Geometry (c.A ω) P t C K)
    (hb : r.Same (b.A ω)) (hb' : r.Same (b'.A ω))
    (W : UnitTorusOperator) (a σ x : ℝ) (u : UnitTorusDomain) :
    drive (pencil b ω P a σ x) W (r.ext u) =
      drive (pencil b' ω P a σ x) W (r.ext u) := by
  rw [drive_apply,drive_apply,shift_apply,shift_apply,base,base,
    LinearMap.sub_apply,LinearMap.sub_apply,hb.2,hb'.2]

theorem two (r : Geometry (c.A ω) P t C K) (hr : Flat r)
    (hb : r.Same (b.A ω)) (hb' : r.Same (b'.A ω)) (y : Data c ω P t σ U)
    (ht : 0 < t) (hs : 0 < σ) (hu : t*σ ≤ 1) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hp : ‖P‖ ≤ 1) (hP : P.adjoint = P)
    (ha : 0 < a) (hx : 0 ≤ x*a) (hm : t*(x*a) ≤ 1)
    (hg : Positive (boost (c.A ω) t))
    (hi : IsDomainInverse (drive (pencil b ω P a σ x) W) T)
    (hn : ‖T‖ ≤ σ⁻¹)
    (hi' : IsDomainInverse (drive (pencil b' ω P a σ x) W) T')
    (hn' : ‖T'‖ ≤ σ⁻¹) (hH : 1 + ‖W‖*σ⁻¹ ≤ H) :
    let V := drive (base c ω (-σ)) W.adjoint y.v
    let F := drive (base c ω σ) W y.u
    let q := localNorm P (LocalAverage.inverse b ω P a σ x) t
    let q' := localNorm P (LocalAverage.inverse b' ω P a σ x) t
    t*‖⟪V,(T'-T) F⟫_ℂ‖ ≤ (1+8*H^2)*((Collar.charge C K U)^2 * cost C q' q) := by
  intro V F q q'
  have hu' := outside b b' c ω r hb hb' W a σ x y.u
  have hv' := outside b b' c ω r hb hb' W.adjoint a (-σ) x y.v
  rw [cancel (drive_dual (signs b ω P a σ x) W) (drive_dual (signs b' ω P a σ x) W)
      hi hi' _ _ hu' hv',ContinuousLinearMap.sub_apply,inner_sub_right]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans ?_
  have h₀ := one b c ω r hr hb y ht hs hu hc hk hp hP ha hx hm hg hi hn hH
  have h₁ := one b' c ω r hr hb' y ht hs hu hc hk hp hP ha hx hm hg hi' hn' hH
  dsimp only at h₁
  rw [← hu',← hv'] at h₁
  rw [mul_add,cost,sq (Collar.charge _ _ _),mul_add (Collar.charge _ _ _ * _),mul_add (1+8*H^2)]
  exact add_le_add h₁ h₀

end Critical.Collar.Node

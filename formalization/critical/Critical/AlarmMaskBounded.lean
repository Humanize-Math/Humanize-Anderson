import Critical.AlarmMaskReserve

/-! No internal oscillations survive on trajectories with a bounded
number of previous cuts. The free graph norm on such a trajectory is
bounded after rescaling by its observation time. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem bare_graph {Z : Type} [MeasurableSpace Z] (p : Sample Z)
    (z : Z) (u : UnitTorusDomain) :
    ‖bareDomainOperator 1 u‖ ≤ 2*(‖p.A z u‖+‖p.V z‖*‖(u:UnitTorusL2)‖) := by
  have hb : bareDomainOperator 1 u = torusFreeGenerator 1 u := by simp [bareDomainOperator]
  have hc : ‖p.ref.D u‖ ≤ ‖p.A z u‖+‖p.V z‖*‖(u:UnitTorusL2)‖ := by
    refine le_trans ?_ (add_le_add le_rfl ((p.V z).le_opNorm _))
    exact (by rw [Sample.apply,add_sub_cancel_right] : ‖p.ref.D u‖ =
        ‖p.A z u - p.V z u‖).le.trans (norm_sub_le _ _)
  have he := p.ref.near u
  rw [norm_sub_rev] at he
  rw [hb]
  linarith only [he,hc,norm_sub_norm_le (torusFreeGenerator 1 u) (p.ref.D u)]

namespace Series
variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W φ L B)
    {J : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ J)

include hr hj

theorem bounded_graph (d : ℕ) (f : EuclideanRealL2) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (v n).time*‖bareDomainOperator 1 ((x.track n).u d f)‖ ≤ C := by
  let G := 1+q.setup.g
  let A := (1+(10*q.setup.δ)⁻¹)*‖f‖
  let Y := G^d*(G^(J+1)*q.setup.potential)
  let Z := (10*q.setup.δ)⁻¹*‖f‖
  refine ⟨2*(A+Y*Z),?_⟩
  filter_upwards [hj] with n hn
  let w := windows v z n
  let r := x.track n
  let k := (v n).j-d
  let p := (v n).p.pre k
  let u := r.u d f
  let t := (v n).time
  have ht : 0 < t := w.pos
  have he : G^d > 0 := pow_pos (add_pos zero_lt_one q.setup.ratio) _
  have hb : t*‖p.A (z n) u‖ ≤ A := by
    have hh := r.source_bound d f
    rw [r.Hamiltonian] at hh
    have hi : w.L^2 = t⁻¹ := by rw [show t = (w.L^2)⁻¹ from w.inv_sq.symm,inv_inv]
    rw [← le_inv_mul_iff₀ ht,← hi]
    exact hh
  have hy : t*‖p.V (z n)‖ ≤ Y := by
    have hl := r.bottom d
    rw [r.exact_time] at hl
    have hu := (hr n).bounded_steps k ((Nat.sub_le _ _).trans_lt (v n).inside) J
      ((Nat.sub_le _ _).trans hn) (z n)
    unfold Y
    rw [← inv_mul_le_iff₀ he,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hu
  refine (mul_le_mul_of_nonneg_left (bare_graph p (z n) u) ht.le).trans ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,mul_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add hb
    (mul_le_mul hy (x.bound d f n) (norm_nonneg _) ((mul_nonneg ht.le (norm_nonneg _)).trans hy)))
    zero_le_two

theorem raw_strong (hg : Matrices v) (a : TestingScale (windows v z))
    (d : ℕ) (f : EuclideanRealL2) (hs : a.frozen) :
    Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) - x.distorted d a true p (x.R d f))
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨C,hC⟩ := x.bounded_graph hr hj d f
  let y (p : ℕ × ℕ) := a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((x.track p.2).u d f)
  have hh : Tendsto (fun p => y p-((x.track p.2).u d f:UnitTorusL2))
      rareIteratedLimit (𝓝 0) := by
    have ht := a.small.mul_const (2*C)
    rw [zero_mul] at ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) ((iterated_second.eventually hC).mono fun p hp => ?_) ht)
    let u := (x.track p.2).u d f
    let c := Screen.corr (v p.2).p.a (a.τ p)
    have ht' : 0 < (v p.2).time := (windows v z p.2).pos
    have hs' := a.positive p
    have he := mul_le_mul_of_nonneg_left hp (div_nonneg hs'.le ht'.le)
    rw [← mul_assoc,div_mul_cancel₀ _ ht'.ne'] at he
    have hm := norm_smul (a.τ p) (c u - (a.τ p)⁻¹ • (u:UnitTorusL2))
    rw [smul_sub,smul_inv_smul₀ hs'.ne',Real.norm_of_nonneg hs'.le] at hm
    change ‖a.τ p • c u - (u:UnitTorusL2)‖ ≤ a.τ p/(v p.2).time*(2*C)
    rw [hm]
    exact (mul_le_mul_of_nonneg_left (HalfMask.corr_error hs' _ _) hs'.le).trans
      (by linarith only [he])
  have ht := ((x.reserve hr hg a d f hs).sub hh).sub (a.remove_all (x.R d f))
  rw [sub_zero,sub_zero] at ht
  refine ht.congr' (.of_forall fun p => ?_)
  dsimp only [y]
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
  rfl

end Series
end Critical.Shield.Alarm

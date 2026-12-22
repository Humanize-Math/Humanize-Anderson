import Critical.AlarmInterior
import Critical.AlarmTesting

/-! Spectral projection selection with a uniformly bounded absolute
covariance integral. Only one scaled constant-mode variance has to
converge. The signed replacement error is of order L⁻²⁰. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter Function MeasureTheory PAM4D Set Seed
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


private theorem flat_error_limit {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) (A : ℝ) :
    Tendsto (fun n => L n * (A * L n^(-20:ℝ))) atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 19)).comp hl).const_mul A
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with n hn
  change A * L n ^ (-19:ℝ) = _
  rw [show (-19:ℝ) = 1 + (-20) by norm_num,Real.rpow_add hn,Real.rpow_one]
  ring

structure WideData (μ : Measure Z) (V : ℕ → Z → UnitTorusOperator)
    (L : ℕ → ℝ) (ψ : ℕ → C(UnitTorus × UnitTorus, ℝ)) (v D : ℝ) where
  t : ℕ → ℝ
  ht : ∀ n, 0 < t n
  kernel : ∀ n, Kernel μ (V n) (ht n)
  r : ℕ → ℝ
  hr : ∀ n, 0 < r n
  A : ℝ
  H : ℝ
  pos : 0 ≤ A ∧ 0 ≤ H
  mass : Tendsto (fun n => L n * ProbabilityTheory.variance (Kernel.constant (V n)) μ) atTop (𝓝 v)
  test : Tendsto (fun n => Kernel.datum (ψ n)) atTop (𝓝 D)
  osc : ∀ᶠ n in atTop, ∀ z : Fin 3 → UnitTorus,
    (∫ x : UnitTorus, |anchoredCoarseCovarianceTest (ψ n) univ x z - ψ n (x,x)^2|) ≤
      (A/r n) * uvVertexDiameter (Fin.cons 0 z)
  weighted : ∀ᶠ n in atTop, (kernel n).weight (L n^(-20:ℝ)*r n) ≤ H

namespace WideData
variable {V : ℕ → Z → UnitTorusOperator} {L : ℕ → ℝ}
  {ψ : ℕ → C(UnitTorus × UnitTorus, ℝ)} {v D : ℝ} (a : WideData μ V L ψ v D)

def value (n : ℕ) := centeredKernelStatistic μ
  (physicalFullKernelCellPairing (a.ht n) (V n) (ψ n) univ)

omit [IsProbabilityMeasure μ] in
theorem measured (n : ℕ) : Measurable (a.value n) :=
  (measurable_physicalFullKernelCellPairing (a.ht n) (V n) (a.kernel n).meas (ψ n) univ).sub_const _

theorem centered (n : ℕ) : (∫ z, a.value n z ∂μ) = 0 := by
  let k := a.kernel n
  have hi := (integrable_and_exp_centered_physicalFullKernelCellPairing
    (a.ht n) (V n) k.meas (ψ n) (μ := μ) (B := k.b) (k.bound.mono fun _ hw x y => hw (x,y))).1
  unfold value centeredKernelStatistic
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]

omit [IsProbabilityMeasure μ] in
theorem bounded (n : ℕ) {B : ℝ} (hb : ∀ z, ‖V n z‖ ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, |a.value n z| ≤ c := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  let Y := physicalFullKernelCellPairing (a.ht n) (V n) (ψ n) univ
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  obtain ⟨A,hA,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le (a.ht n)
  let c := ‖ψ n‖*(A*|B|)
  refine ⟨c+|∫ z, Y z ∂μ|,by unfold c; positivity,fun z =>
    (abs_sub _ _).trans (add_le_add ?_ le_rfl)⟩
  change |Y z| ≤ c
  have h := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun q => ψ n q * (physicalHeatSmoothedKernel (a.ht n) (V n z) q).re)
    (C := c) (ae_of_all _ fun q => by
      rw [norm_mul,Real.norm_eq_abs ((physicalHeatSmoothedKernel (a.ht n) (V n z) q).re)]
      exact mul_le_mul ((ψ n).norm_coe_le_norm q) ((Complex.abs_re_le_norm _).trans
        ((hHeat (V n z) q).trans (mul_le_mul_of_nonneg_left ((hb z).trans (le_abs_self B)) hA)))
          (abs_nonneg _) (norm_nonneg _))
  simpa only [Y,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ,
    Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using h

theorem screened (hl : Tendsto L atTop atTop)
    (hb : ∀ n, ∃ B : ℝ, ∀ z, ‖V n z‖ ≤ B)
    {k : ℕ} (C : ℝ)
    (hc : ∀ᶠ n in atTop, ∃ b : Blocks μ k (a.value n),
      b.B ≤ C*L n^(-20:ℝ) ∧ b.d ≤ C*L n^(-20:ℝ) ∧
      max (ProbabilityTheory.variance b.strip μ) b.cost ≤
        C*L n^(-3:ℝ)) :
    Nonempty (Screened (fun _ => μ) a.value L v D) := by
  let Good (n : ℕ) (b : Blocks μ k (a.value n)) :=
    b.B ≤ C*L n^(-20:ℝ) ∧ b.d ≤ C*L n^(-20:ℝ) ∧
      max (ProbabilityTheory.variance b.strip μ) b.cost ≤ C*L n^(-3:ℝ)
  have he (n : ℕ) : ∃ b : Blocks μ k (a.value n), (∃ d, Good n d) → Good n b := by
    by_cases h : ∃ d, Good n d
    · obtain ⟨b,he⟩ := h
      exact ⟨b,fun _ => he⟩
    obtain ⟨B,hB⟩ := hb n
    obtain ⟨c,hc,h⟩ := a.bounded n hB
    exact ⟨trivialBlocks k hc (a.measured n) h (a.centered n),fun he => (‹¬ ∃ d, Good n d› he).elim⟩
  choose b h using he
  have hh : ∀ᶠ n in atTop, Good n (b n) := hc.mono h
  refine ⟨⟨k,0,C,C,b,fun n => Kernel.datum (ψ n),
    fun n => (ProbabilityTheory.variance (Kernel.constant (V n)) μ : ℂ),
    fun n => a.A*a.H*L n^(-20:ℝ),?_,a.test,
    flat_error_limit hl _,?_,hh.mono fun _ hr => by simpa only [pow_zero,mul_one] using hr.1,
    hh.mono fun _ hr => hr.2.1,hh.mono fun _ hr => by simpa only [pow_zero,mul_one] using hr.2.2⟩⟩
  · simpa only [Function.comp_def,Complex.ofReal_mul] using
      (Complex.continuous_ofReal.tendsto _).comp a.mass
  · filter_upwards [a.osc,a.weighted,hl.eventually_gt_atTop 0] with n hx hy hz
    have hr := a.hr n
    have hρ := mul_pos (Real.rpow_pos_of_pos hz (-20:ℝ)) hr
    refine ((a.kernel n).replace hρ (div_nonneg a.pos.1 hr.le) (ψ n) hx).trans
      ((mul_le_mul_of_nonneg_left hy
        (mul_nonneg (div_nonneg a.pos.1 hr.le) hρ.le)).trans_eq ?_)
    field_simp
    ring

end WideData

variable {V : ℕ → Z → UnitTorusOperator} {L : ℕ → ℝ}
  {ψ : ℕ → C(UnitTorus × UnitTorus, ℝ)} {v D : ℝ}

structure WideTiles (d : WideData μ V L ψ v D) where
  φ : UnitTorusMollifier
  C : ℝ
  B : ℝ
  positive : 0 ≤ C ∧ 0 ≤ B
  range : ∀ᶠ n in atTop, d.r n ≤ 1
  bound : ∀ᶠ n in atTop, ‖ψ n‖ ≤ B/(d.r n)^2
  point : ∀ᶠ n in atTop, ∀ x y, ‖ψ n (x,y)‖ ≤ (B/(d.r n)^2)*coarsePolynomialWeight (d.r n) x
  patches : ∀ᶠ n in atTop, let ρ := L n^(-20:ℝ)*d.r n;
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ C*L n*ρ ∧
      Nonempty (Patches μ (V n) (d.ht n) (ψ n) ρ R (C*ρ^2*L n^4) (C*ρ^2*L n^(-60:ℝ)))

theorem WideTiles.screened {d : WideData μ V L ψ v D} (c : WideTiles d)
    (hl : Tendsto L atTop atTop)
    (hb : ∀ n, ∃ B : ℝ, ∀ z, ‖V n z‖ ≤ B) :
    Nonempty (Screened (fun _ => μ) d.value L v D) := by
  obtain ⟨K,_,hk⟩ := breakdown_uniform c.positive.1 c.positive.2 d.pos.2
  apply d.screened (k := 9^4-1) hl hb K
  filter_upwards [hl.eventually hk,c.range,c.point,c.bound,d.weighted,c.patches] with
    n hn hr hp hu hw h
  obtain ⟨R,hR,hs,⟨hP⟩⟩ := h
  exact hn (d.kernel n) c.φ (d.hr n) hr rfl hR hs (ψ n) hp hu hw hP


variable {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {b : ℕ → Visit μ valid}

structure WideTests (b : ℕ → Visit μ valid) (M J : ℝ) extends Faults b M where
  f : ℕ → EuclideanRealL2
  step : ∀ n, (b n).Retained
  U : ℕ → ℝ
  pos : ∀ n, 0 ≤ U n
  uniform : ∀ n z, ‖((b n).p.pre (step n).k).V z‖ ≤ U n
  t : ℕ → ℝ
  ht : ∀ n, 0 < t n
  left : ℕ → ℕ → C(UnitTorus,ℝ)
  right : ℕ → ℕ → C(UnitTorus,ℝ)
  estimates : ∀ (T : Finset ℕ) (q : T → ℚ), ∃ d : WideData μ (fun n => (step n).effective)
    (length b) (fun n => physicalCoarseTensorTest (fun i : T => (q i : ℝ))
      (fun i => left n i) (fun i => right n i)) (variance M) (‖∑ i : T, (q i : ℝ) • f i‖^2),
    d.t = t ∧ Nonempty (WideTiles d)
  limits : Limits b f (fun n z j => (step n).centered ((b n).vector (ht n) (left n j))
    ((b n).vector (ht n) (right n j)) z) bad J

def WideTests.blocks {M J : ℝ} (a : WideTests b M J) (hl : Tendsto (length b) atTop atTop) :
    BlockData b M J where
  toFaults := a.toFaults
  f := a.f
  step := a.step
  left n i := (b n).vector (a.ht n) (a.left n i)
  right n i := (b n).vector (a.ht n) (a.right n i)
  limits := a.limits
  sums T q := Classical.choice (by
    obtain ⟨d,hd,⟨c⟩⟩ := a.estimates T q
    have hu : ∀ n, ∃ B : ℝ, ∀ z, ‖(a.step n).effective z‖ ≤ B :=
      fun n => ⟨_,fun z => (a.step n).effective_norm (a.pos n) z (a.uniform n z)⟩
    have he : (fun n z => ∑ i : T, (q i : ℝ) *
        (a.step n).centered ((b n).vector (a.ht n) (a.left n i))
          ((b n).vector (a.ht n) (a.right n i)) z) = d.value := by
      funext n
      have hh := (a.step n).tensor (a.pos n) (.of_forall (a.uniform n)) (a.ht n)
        (fun i : T => (q i : ℝ)) (fun i => a.left n i) (fun i => a.right n i)
      have hm (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (h : r = s)
          (ψ : C(UnitTorus × UnitTorus, ℝ)) :
          physicalFullKernelCellPairing hr (a.step n).effective ψ univ =
          physicalFullKernelCellPairing hs (a.step n).effective ψ univ := by subst r; rfl
      exact hh.trans (congrArg (centeredKernelStatistic μ) (hm _ _ (a.ht n) (d.ht n)
        (congrFun hd.symm n) _))
    rw [he]
    exact c.screened hl hu)


structure WideCut (b : ℕ → Visit μ valid) (M J : ℝ) extends Faults b M where
  step : ∀ n, (b n).Retained
  U : ℕ → ℝ
  pos : ∀ n, 0 ≤ U n
  uniform : ∀ n z, ‖((b n).p.pre (step n).k).V z‖ ≤ U n
  high : ∀ n, (b n).p.i.length ≤ 2*(b n).p.N
  t : ℕ → ℝ
  ht : ∀ n, 0 < t n
  kernel : ∀ n, Kernel μ (step n).effective (ht n)
  H : ℝ
  Hpos : 0 ≤ H
  mass : Tendsto (fun n => length b n *
    ProbabilityTheory.variance (Kernel.constant (step n).effective) μ) atTop (𝓝 (variance M))
  weighted : ∀ᶠ n in atTop, (kernel n).weight (length b n^(-20:ℝ)*(b n).radius) ≤ H
  φ : UnitTorusMollifier
  C : ℝ
  Cpos : 0 ≤ C
  patches : ∀ᶠ n in atTop, let ρ := length b n^(-20:ℝ)*(b n).radius;
    ∀ ψ, ∃ R : ℝ, 0 ≤ R ∧ R ≤ C*length b n*ρ ∧
      Nonempty (Patches μ (step n).effective (ht n) ψ ρ R (C*ρ^2*length b n^4)
        (C*ρ^2*length b n^(-60:ℝ)))
  f : ℕ → Endpoint
  g : ℕ → Endpoint
  limits : Limits b (fun j => Endpoint.target (f j) (g j))
    (fun n z j => (step n).centered ((b n).vector (ht n) ((f j).window (b n).radius_pos n))
      ((b n).vector (ht n) ((g j).window (b n).radius_pos n)) z) bad J

variable {M J : ℝ}

def WideCut.tests (x : WideCut b M J) (hl : Tendsto (length b) atTop atTop) :
    WideTests b M J where
  toFaults := x.toFaults
  f j := Endpoint.target (x.f j) (x.g j)
  step := x.step
  U := x.U
  pos := x.pos
  uniform := x.uniform
  t := x.t
  ht := x.ht
  left n j := (x.f j).window (b n).radius_pos n
  right n j := (x.g j).window (b n).radius_pos n
  limits := x.limits
  estimates := by
    intro T q
    have hh := Visit.period hl x.high
    obtain ⟨hd,B,hB,h⟩ := Endpoint.control x.f x.g (fun n => (b n).radius_pos) T q hh
    refine ⟨⟨x.t,x.ht,x.kernel,fun n => (b n).radius,fun n => (b n).radius_pos,
      B,x.H,⟨hB,x.Hpos⟩,x.mass,hd,h.mono (fun _ hu => hu.2.2),x.weighted⟩,rfl,
      ⟨⟨x.φ,x.C,B,⟨x.Cpos,hB⟩,?_,h.mono (fun _ hu => hu.2.1),h.mono (fun _ hu => hu.1),?_⟩⟩⟩
    · exact (hh.eventually_ge_atTop (1:ℝ)).mono fun n hn =>
        (one_le_div (b n).radius_pos).mp hn
    · exact x.patches.mono fun _ hn => hn _

def WideCut.blocks (x : WideCut b M J) (hl : Tendsto (length b) atTop atTop) :
    BlockData b M J := (x.tests hl).blocks hl


end Critical.Shield.Alarm

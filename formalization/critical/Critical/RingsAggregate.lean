import Critical.RingsInsert

/-! Mass and localized forcing, summed over an arbitrary finite collection
of centers of bounded multiplicity. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsAggregateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {R K : ℝ}
open Classical

structure Patch (R K : ℝ) where
  ι : Type
  I : Finset ι
  center : ι → UnitTorus
  overlap : ∀ x, ((I.filter (fun i => x ∈ Metric.closedBall (center i) R)).card:ℝ) ≤ K

namespace Patch
variable (p : Patch R K)

def total (u : UnitTorusL2) (s : ℝ) := ∑ i ∈ p.I, mass (p.center i) s u

theorem total_le (hs : s ≤ R) (u : UnitTorusL2) :
    p.total u s ≤ K*‖u‖^2 := by
  let f (i : p.ι) := (Metric.closedBall (p.center i) s).indicator (fun x => ‖u x‖^2)
  have hi (i) : Integrable (f i) ν₀ := (square_int u).indicator measurableSet_closedBall
  have he (x : UnitTorus) : (∑ i ∈ p.I, f i x) ≤ K*‖u x‖^2 := by
    have hh : (∑ i ∈ p.I, f i x) =
        ((p.I.filter (fun i => x ∈ Metric.closedBall (p.center i) s)).card:ℝ)*‖u x‖^2 := by
      simp only [f,indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [hh]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (p.overlap x)) (sq_nonneg _)
    apply Nat.cast_le.mpr
    exact Finset.card_le_card fun i hi' => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi').1,Metric.closedBall_subset_closedBall hs
        (Finset.mem_filter.mp hi').2⟩
  have h := integral_mono (integrable_finset_sum p.I (fun i _ => hi i)) ((square_int u).const_mul K)
    (show (fun x => ∑ i ∈ p.I, f i x) ≤ (fun x => K*‖u x‖^2) from he)
  rw [integral_finset_sum _ (fun i _ => hi i),integral_const_mul,
    complexL2_integral_norm_sq] at h
  simp only [f,integral_indicator measurableSet_closedBall] at h
  exact h

variable (d : ∀ i, Gate (p.center i) s B)

def clip (i : p.ι) := torusMultiplication (complexify (d i).p.θ)

theorem clip_le (i : p.ι) (u : UnitTorusL2) :
    ‖p.clip d i u‖^2 ≤ mass (p.center i) (128*s) u := by
  rw [mass,← complexL2_integral_norm_sq,← integral_indicator measurableSet_closedBall]
  refine integral_mono_ae (square_int _) ((square_int _).indicator measurableSet_closedBall) ?_
  filter_upwards [torusMultiplication_coe (complexify (d i).p.θ) u] with x hx
  change p.clip d i u x = (((d i).p.θ x):ℂ)*u x at hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((d i).p.interval x).1]
  by_cases h : x ∈ Metric.closedBall (p.center i) (128*s)
  · rw [indicator_of_mem h]
    exact pow_le_pow_left₀ (mul_nonneg ((d i).p.interval x).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) ((d i).p.interval x).2) 2
  rw [indicator_of_not_mem h,((d i).outside x (lt_of_not_ge (mt Metric.mem_closedBall.mpr h))).1,
    zero_mul]
  norm_num

theorem clip_sum (h : 128*s ≤ R) (u : UnitTorusL2) :
    (∑ i ∈ p.I, ‖p.clip d i u‖^2) ≤ K*‖u‖^2 :=
  (Finset.sum_le_sum (fun i _ => p.clip_le d i u)).trans (p.total_le h u)

theorem tests (hK : 0 ≤ K) (h : 128*s ≤ R) (u : UnitTorusDomain) (f : UnitTorusL2) :
    (∑ i ∈ p.I, |(⟪f,((d i).p.cut ((d i).p.cut u):UnitTorusL2)⟫_ℂ).re|) ≤
      K*‖f‖*‖(u:UnitTorusL2)‖ := by
  refine le_trans (b := ∑ i ∈ p.I, ‖p.clip d i f‖*‖p.clip d i u‖)
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · have hh : ⟪f,((d i).p.cut ((d i).p.cut u):UnitTorusL2)⟫_ℂ =
        ⟪p.clip d i f,p.clip d i u⟫_ℂ :=
      torusMultiplication_symmetric (complexify (d i).p.θ) (fun _ => Complex.conj_ofReal _) f _
    rw [hh]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ((mul_le_mul
    (Real.sqrt_le_sqrt (p.clip_sum d h f)) (Real.sqrt_le_sqrt (p.clip_sum d h u))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul hK,Real.sqrt_mul hK,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_mul_mul_comm,← sq,Real.sq_sqrt hK,mul_assoc]

theorem crude (hK : 0 ≤ K) (h : 128*s ≤ R) (u : UnitTorusDomain) (V : UnitTorusOperator) :
    (∑ i ∈ p.I, defect (embed V) (d i).p.cut u) ≤ 2*‖V‖*K*‖(u:UnitTorusL2)‖^2 := by
  refine le_trans (b := ∑ i ∈ p.I, (‖V‖*‖p.clip d i u‖^2 +
    |(⟪V (u:UnitTorusL2),((d i).p.cut ((d i).p.cut u):UnitTorusL2)⟫_ℂ).re|))
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [defect,sub_eq_add_neg]
    apply add_le_add _ (neg_le_abs _)
    exact (le_abs_self _).trans ((entry_norm V (p.clip d i u) (p.clip d i u)).trans_eq
      (by rw [mul_assoc,sq]))
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (p.clip_sum d h u) (norm_nonneg _))
    (p.tests d hK h u (V (u:UnitTorusL2)))).trans ?_
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (V.le_opNorm (u:UnitTorusL2)) hK) (norm_nonneg (u:UnitTorusL2))
  linarith only [hi]

end Patch
end Critical.Shield.Rings

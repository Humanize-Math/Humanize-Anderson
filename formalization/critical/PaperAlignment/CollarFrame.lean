import PaperAlignment.CollarEnergy

noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000

variable {A M H : Hamiltonian} {P E W : UnitTorusOperator} {t C L K a : ℝ}
  {χ : Cut} {f : UnitTorusL2}

def amplitude (E W : UnitTorusOperator) (t : ℝ) (u f : UnitTorusL2) :=
  Real.sqrt (‖E u‖^2 + t^2*(‖E f‖^2 + ‖E (W u)‖^2))

theorem amplitude_bounds (ht : 0 < t) (E W : UnitTorusOperator) (u f : UnitTorusL2) :
    ‖E u‖ ≤ amplitude E W t u f ∧ t*‖E f‖ ≤ amplitude E W t u f ∧
       t*‖E (W u)‖ ≤ amplitude E W t u f := by
  unfold amplitude
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith only [show 0 ≤ t^2*(‖E f‖^2 + ‖E (W u)‖^2) by positivity])
  · constructor <;> apply Real.le_sqrt_of_sq_le <;>
      nlinarith only [sq_nonneg ‖E u‖, sq_nonneg (t*‖E f‖),sq_nonneg (t*‖E (W u)‖)]

structure Frame (d : Zone A P t C) (r : Zone M P t C)
    (H : Hamiltonian) (χ : Cut) (a K : ℝ) (E : UnitTorusOperator) : Prop where
  agree : Agreement d M H χ a K
  same : d.cut = r.cut
  form : ∀ z, diag H z = energy M t z
  inside : ∀ z : UnitTorusDomain, ‖P z‖ ≤ ‖E z‖
  plateau : ∀ z : UnitTorusDomain, E.adjoint ((z:UnitTorusL2)-(χ z:UnitTorusL2)) =
    (z:UnitTorusL2)-(χ z:UnitTorusL2)
  support : ∀ z : UnitTorusDomain, E.adjoint (r.cut (r.cut z)) = (r.cut (r.cut z):UnitTorusL2)

variable {d : Zone A P t C} {r : Zone M P t C}
namespace Frame
variable (h : Frame d r H χ a K E)
include h

theorem incoming (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (u : UnitTorusDomain)
    (hp' : ‖P u‖ ≤ L) (hm : t*‖E (M u)‖ ≤ 2*L) :
    Real.sqrt (diag H (d.cut u)) ≤ Real.sqrt (2+C)*L := by
  have hn := (norm_nonneg _).trans hp'
  have hu : ‖(r.cut (r.cut u):UnitTorusL2)‖ ≤ L :=
    (r.bound _).trans (((P.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp)).trans ((r.bound _).trans hp'))
  rw [h.same,h.form]
  refine (Real.sqrt_le_sqrt ((r.ims u).trans ?_)).trans_eq
    (show Real.sqrt ((2+C)*L^2) = _ by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hn])
  rw [add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp' 2) hc)
  have he : ⟪M u,(r.cut (r.cut u):UnitTorusL2)⟫_ℂ =
      ⟪E (M u),(r.cut (r.cut u):UnitTorusL2)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,h.support]
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) ht.le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul hm hu (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem local_bound (ht : 0 < t) (ha : 0 ≤ a) (hu : t*a ≤ 1) (u z : UnitTorusDomain) :
    t*‖⟪M u-A (χ u),(z:UnitTorusL2)⟫_ℂ‖ ≤
      ‖comm H χ u z‖ + (t*‖E (M u)‖+‖P u‖)*‖P z‖ := by
  have he : ⟪M u,(z:UnitTorusL2)-(χ z:UnitTorusL2)⟫_ℂ =
      ⟪E (M u),(z:UnitTorusL2)-(χ z:UnitTorusL2)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,h.plateau]
  nth_rw 1 [← Real.norm_of_nonneg ht.le]
  rw [← Complex.norm_real,← norm_mul,h.agree.residual,he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [add_assoc,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (mul_nonneg ht.le ha),add_mul,mul_assoc t ‖E (M u)‖]
  refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.agree.inside z)
      (norm_nonneg _))) ht.le) ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.agree.outside u) (norm_nonneg _)))

def cost (C K : ℝ) := 2*K*Real.sqrt (2+C)+3

theorem local_source (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1)
    (ha : 0 ≤ a) (hu : t*a ≤ 1) (hk : 0 ≤ K) (u : UnitTorusDomain)
    (hp' : ‖P u‖ ≤ L) (hm : t*‖E (M u)‖ ≤ 2*L) :
    d.Source (M u-A (χ u)) (cost C K*L) := by
  have he : 2*K*Real.sqrt (diag H (d.cut u)) + (t*‖E (M u)‖+‖P u‖) ≤ cost C K*L := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (h.incoming ht hc hp u hp' hm)
      (by positivity : 0 ≤ 2*K)) (add_le_add hm hp')).trans_eq ?_
    unfold cost; ring
  intro z
  have hh (v : UnitTorusDomain) (hv : ‖P v‖ ≤ ‖P z‖) (hc' : comm H χ u v = comm H χ u z) :
      t*‖⟪M u-A (χ u),(v:UnitTorusL2)⟫_ℂ‖ ≤ cost C K*L*d.X z := by
    refine (h.local_bound ht ha hu u v).trans ?_
    rw [hc']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he ((norm_nonneg _).trans (d.le_X z)))
    rw [add_mul _ _ (d.X z)]
    exact add_le_add (h.agree.strip.estimate hk u z)
      (mul_le_mul_of_nonneg_left (hv.trans (d.le_X z)) (by positivity))
  exact ⟨hh z le_rfl rfl,hh _ (d.twice z)
    ((h.agree.strip.support u z).trans (h.agree.strip.support u (d.cut z))).symm⟩

end Frame
end Critical.Collar.General

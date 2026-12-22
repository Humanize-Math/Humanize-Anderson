import Critical.RingsSupport
import Critical.RingsAggregate

/-! The precise account for a realized screened prefix. There is no
dependence on the amplitude of the initial multiplication operator. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {j : ℕ}

structure Layered (A : Hamiltonian) (M n : ℝ) (j : ℕ) where
  times : ℕ → ℝ
  V : ℕ → UnitTorusOperator
  positive : ∀ i, 0 < times i
  increments : ∀ i, Insert (V i) M (times i) n
  account : ∀ {s B : ℝ} {z : UnitTorus}, 0 < s → ∀ (b : Gate z s B) (u : UnitTorusDomain),
    s^2*defect A b.p.cut u ≤ 24*B^2*(mass z (128*s) u-mass z s u) +
      ∑ i ∈ Finset.range j, s^2*defect (embed (V i)) b.p.cut u

private theorem split {A A' : Hamiltonian} (h : ∀ u, A' u = A u + V (u:UnitTorusL2))
    (p : Cut) (u : UnitTorusDomain) :
    defect A' p u = defect A p u + defect (embed V) p u := by
  simp only [defect,h,inner_add_left,Complex.add_re,embed,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,Submodule.subtype_apply]
  ring

def layered {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {β τ N : ℝ} {g : Setup β}
    (hG : matrixCube G (1/8)) (L : ℝ) (i : Cutoff) (c : ℝ)
    (p : Paint (Ω × ℝ)) (r : Mesh g N τ) (hn : 0 < n) (x : Ω × ℝ) (j : ℕ) :
    let d := Seed.sample φ W L i c (matrixKinetic G hG)
    Layered (((p.flow r hn).before d j).A x) g.M n j := by
  intro d
  let f := p.flow r hn
  let V := fun i => (f.layer d i).U (fun _ => true) x
  refine ⟨fun i => r.t (i+1),V,fun _ => r.pos _,fun _ => physical p r hn d x _ _,?_⟩
  intro s B z hs b u
  change s^2*defect ((f.before d j).A x) b.p.cut u ≤ _ + ∑ l ∈ Finset.range j,
    s^2*defect (embed (V l)) b.p.cut u
  induction j with
  | zero =>
    have h : ∀ u : UnitTorusDomain,
        (f.before d 0).A x u = (matrixKinetic G hG).D u + d.V x (u:UnitTorusL2) :=
      fun _ => rfl
    rw [split h,mul_add,Finset.range_zero,Finset.sum_empty]
    exact add_le_add (b.kinetic u hs hG) (mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg _) (b.initial u φ W L i c _ x))
  | succ j ih =>
    have h : ∀ u : UnitTorusDomain, (f.before d (j+1)).A x u =
        (f.before d j).A x u + V j (u:UnitTorusL2) := by
      intro u
      rw [Flow.before,Sample.apply,Sample.apply]
      exact (add_assoc _ _ _).symm
    rw [split h,mul_add,Finset.sum_range_succ,← add_assoc]
    exact add_le_add ih le_rfl

namespace Layered
variable {R K : ℝ} (h : Layered A M n j) (p : Patch R K)
    (b : ∀ i, Gate (p.center i) s B) (u : UnitTorusDomain)

def cost (l : ℕ) :=
  ∑ i ∈ p.I, s^2*defect (embed (h.V l)) (b i).p.cut u

theorem account_total (hs : 0 < s) :
    (∑ i ∈ p.I, s^2*defect A (b i).p.cut u) ≤
      24*B^2*(p.total u (128*s)-p.total u s) + ∑ l ∈ Finset.range j, h.cost p b u l := by
  refine (Finset.sum_le_sum (fun i (_ : i ∈ p.I) => h.account hs (b i) u)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_comm (s := p.I) (t := Finset.range j)]
  rfl

theorem cost_near (hs : 0 < s) (hM : 0 ≤ M) (hn : 0 < n) (l : ℕ)
    (e : ∀ i, Gate (p.center i) (256*max s (Real.sqrt (h.times l))) B) :
    h.cost p b u l ≤ min (fee B M/n^2) (2*M*s^2/h.times l) *
      p.total u (32768*max s (Real.sqrt (h.times l))) := by
  rw [Patch.total,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (b i).localized u hs hM (h.positive l) hn (h.increments l) (e i)

theorem cost_far (hK : 0 ≤ K) (hr : 128*s ≤ R) (l : ℕ) :
    h.cost p b u l ≤ 2*M*s^2/h.times l*K*‖(u:UnitTorusL2)‖^2 := by
  rw [cost,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (p.crude b hK hr u (h.V l)) (sq_nonneg _)).trans ?_
  rw [show 2*M*s^2/h.times l*K*‖(u:UnitTorusL2)‖^2 =
    s^2*(2*(M/h.times l)*K*‖(u:UnitTorusL2)‖^2) by ring]
  gcongr; exact (h.increments l).size

end Layered
end Critical.Shield.Rings

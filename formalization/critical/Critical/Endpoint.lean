import Critical.Clock
import Critical.Radial

/-! §9 used in §10. Integrate in log radius between successive insertions,
charge jumps of the reciprocal variable and compare the determinant only
at the outer endpoints. In the two derivative fields the coefficients are
the evaluated radial and heat integrals, before simplifying their logs. -/
noncomputable section
namespace Critical.TwoLoop
open Set MeasureTheory
set_option maxHeartbeats 800000

/-- A smooth interval of the two-loop evolution. -/
structure Arc where
  i : ℝ
  C : ℝ
  a : ℝ
  d : ℝ
  B : ℝ → ℝ
  Z : ℝ → ℝ
  E : ℝ → ℝ
  F : ℝ → ℝ
  positive : 0 < i
  bound : 16*i ≤ C
  ordered : a ≤ d
  variance : ∀ t ∈ Icc a d, 0 < B t
  large : ∀ t ∈ Icc a d, 1 ≤ X i (B t) (Z t)
  small : ∀ t ∈ Icc a d, 1/2 ≤ 1 + 2*B t*Z t
  kinetic : ∀ t ∈ Icc a d, |Z t| ≤ C
  varDiff : ∀ t ∈ Icc a d,
    HasDerivAt B ((B t)^2*(8*i+B t*integratedVariance i (Z t)+E t)) t
  kinDiff : ∀ t ∈ Icc a d,
    HasDerivAt Z (B t*integratedKinetic i (Z t)+F t) t
  cont : ContinuousOn (fun t => betaError i (E t) (F t)) (Icc a d)

namespace Arc
variable (p : Arc)

theorem segment : Segment p.i p.C p.a p.d p.B p.Z p.E p.F := by
  refine ⟨p.positive,p.bound,p.ordered,p.variance,p.large,p.small,p.kinetic,?_,?_,p.cont⟩
  · intro t ht
    simpa only [integratedVariance_eq] using p.varDiff t ht
  · intro t ht
    simpa only [integratedKinetic_eq] using p.kinDiff t ht

def lo := X p.i (p.B p.a) (p.Z p.a)
def hi := X p.i (p.B p.d) (p.Z p.d)
def cost := ∫ t in p.a..p.d, 3*(p.C*p.B t)^2 + |betaError p.i (p.E t) (p.F t)|

theorem estimate :
    |couplingClock p.hi + p.d - (couplingClock p.lo + p.a)| ≤ p.cost := by
  rw [show couplingClock p.hi + p.d - (couplingClock p.lo + p.a) =
    couplingClock p.hi - couplingClock p.lo + (p.d-p.a) by ring]
  exact p.segment.clockint
end Arc

/-- Determinant endpoints and instantaneous changes, in log radius. -/
structure Run where
  n : ℕ
  nonempty : 0 < n
  p : ℕ → Arc
  same : ∀ j < n, (p j).i = (p 0).i
  time : ℕ → ℝ
  value : ℕ → ℝ
  large : ∀ j ≤ n, 1 ≤ value j
  joins : ∀ j < n, (p j).a = time j ∧ (p j).d = time (j+1)

namespace Run
variable (r : Run)
def term (j : ℕ) := couplingClock (r.value j) + r.time j
def charge (j : ℕ) := |r.value (j+1) - (r.p j).hi| + (r.p j).cost +
  |(r.p j).lo - r.value j|

theorem step (j : ℕ) (hj : j < r.n) : |r.term (j+1) - r.term j| ≤ r.charge j := by
  let p := r.p j
  obtain ⟨ha,hd⟩ := r.joins j hj
  have hh := clock_lipschitz (r.large (j+1) hj) (p.large p.d (right_mem_Icc.mpr p.ordered))
  have hl := clock_lipschitz (p.large p.a (left_mem_Icc.mpr p.ordered)) (r.large j hj.le)
  change |couplingClock (r.value (j+1)) - couplingClock p.hi| ≤ |r.value (j+1) - p.hi| at hh
  change |couplingClock p.lo - couplingClock (r.value j)| ≤ |p.lo - r.value j| at hl
  have he := p.estimate
  change p.a = _ at ha
  change p.d = _ at hd
  rw [ha,hd] at he
  unfold term charge
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hl,abs_le.mp he]

def total := ∑ j ∈ Finset.range r.n, r.charge j
theorem sum : |r.term r.n - r.term 0| ≤ r.total := by
  rw [← Finset.sum_range_sub r.term]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj => r.step j (Finset.mem_range.mp hj))
end Run

/-- Lower endpoint data. The error e is the remainder in the expansion
of b₀ divided by q². The supplied terminal value is the measured Y. -/
structure Endpoint where
  run : Run
  D : ℝ
  q : ℝ
  A : ℝ
  L : ℝ
  U : ℝ
  b₀ : ℝ
  e : ℝ
  r : ℝ
  microscopic : -L < run.time 0
  macroscopic : run.time run.n < 0
  hq : 0 < q
  hD : 0 < D
  hU : U = D*(run.time 0 + L) + A - D/2 + e
  hsmall : 0 < 1+q*U
  hlow : b₀ = q+q^2*U
  hr : 0 < r
  hra : r ≤ run.value 0
  hry : r ≤ 1/(D*q)

namespace Endpoint
variable (p : Endpoint)
def finite := finitePart p.D p.A
def physical := couplingClock (1/(p.D*p.q)) - p.L
def penalty := p.run.total + |p.run.value 0 - (1/(p.D*p.b₀)+1/8)| +
  |p.q*p.U^2/(p.D*(1+p.q*p.U)) - p.e/p.D| +
  (21/32)*(|p.run.value 0 - 1/(p.D*p.q)|/p.r)

theorem initial : |p.run.term p.run.n - (p.physical+p.finite)| ≤ p.penalty := by
  have hi := lower_expansion p.hq p.hD p.hU p.hsmall p.hlow
  have hl := clock_log_bound p.hr p.hra p.hry
  have hs := p.run.sum
  have h₁ := abs_le.mp (le_refl |p.run.value 0 - (1/(p.D*p.b₀)+1/8)|)
  have h₂ := abs_le.mp (le_refl |p.q*p.U^2/(p.D*(1+p.q*p.U)) - p.e/p.D|)
  simp only [penalty,physical,finite,Run.term,couplingClock] at hs ⊢
  rw [abs_le]
  constructor <;> linarith only [hi,abs_le.mp hl,abs_le.mp hs,h₁,h₂]

/-- At fixed s both endpoint flows finish at log s. This cancellation
is not valid for measurements at different radii. -/
theorem compare (q : Endpoint) {x y B : ℝ} (hd : p.run.time p.run.n = q.run.time q.run.n)
    (hx : p.penalty + |p.physical - x| ≤ B/4)
    (hy : q.penalty + |q.physical - y| ≤ B/4)
    (hm : |couplingClock (p.run.value p.run.n) - couplingClock (q.run.value q.run.n)| ≤ B/4)
    (hf : |p.finite - q.finite| ≤ B/4) : |x-y| ≤ B := by
  have hp := p.initial
  have hq := q.initial
  unfold Run.term at hp hq
  rw [hd] at hp
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hq,abs_le.mp hm,abs_le.mp hf,
    hx,hy,le_abs_self (p.physical-x),neg_le_abs (p.physical-x),
    le_abs_self (q.physical-y),neg_le_abs (q.physical-y)]
end Endpoint
end Critical.TwoLoop

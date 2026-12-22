import Critical.GapStart
import Critical.GapRandom
import Critical.GapRadii
import Critical.GapBoxes
import Critical.GapTruncation
import Critical.NodeBounds

/-! The two endpoints of the damped readout come from one sequence of
mask insertions. The initial bound is on the clipped potential. At r
the current reference symbol is used, at d the measurement uses the
identity matrix. Neither endpoint has an assumed spectral gap. -/
noncomputable section
namespace Critical.Screen
open FixedMass PAM4D MeasureTheory Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The factor 1/20 is the inner radius of the cutoff plateau and 1/10
is its support radius. Time t is the squared insertion radius. -/
structure Truncated {t : ℝ} (b : Change t) (n : ℝ) where
  time : b.σ = t/n^2
  χ : UnitTorus × UnitTorus → ℝ
  measurable : Measurable χ
  bound : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1
  inner : ∀ x y, dist x y ≤ Real.sqrt t/20 → χ (x,y) = 1
  outer : ∀ x y, Real.sqrt t/10 ≤ dist x y → χ (x,y) = 0
  op : b.Φ = CutHeat.operator b.pos measurable bound

namespace Truncated
variable {t n : ℝ} {b : Change t} (h : Truncated b n)
include h

theorem estimate (ht : 0 < t) (_hn : 0 < n) :
    ‖massiveHeat 1 b.σ b.pos - b.Φ‖ ≤ t/n^2 + 4*Real.exp (-(n^2)/3200) := by
  have hc := (CutHeat.of_radius b.pos (by positivity : 0 < Real.sqrt t/20)
    h.measurable h.bound h.inner).bound
  have he : -((Real.sqrt t/20)^2)/(8*b.σ) = -(n^2)/3200 := by
    rw [h.time,div_pow,Real.sq_sqrt ht.le]
    field_simp
    ring
  rw [h.op]
  rw [← h.time,← he]
  exact hc

def spread {S E : Set UnitTorus} (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hs : ∀ x ∉ E, ∀ y ∈ S, Real.sqrt t/10 ≤ dist x y) : Spread b.Φ S E where
  N := CutHeat.kernel b.σ h.χ
  B := (torusHeatKernel_bounded (L := 1) b.pos).choose
  measurable := CutHeat.kernel_measurable b.σ h.measurable
  nonneg := (torusHeatKernel_bounded (L := 1) b.pos).choose_spec.1
  bounded z := (CutHeat.kernel_norm_le b.σ h.bound z).trans
    ((torusHeatKernel_bounded (L := 1) b.pos).choose_spec.2 z)
  operator := h.op
  small := hS
  large := hE
  support x hx y hy := by
    rw [CutHeat.kernel,h.outer x y (hs x hx y hy),Complex.ofReal_zero,zero_mul]

end Truncated

structure Run (Ω : Type*) [MeasurableSpace Ω] where
  last : ℕ
  A : ℕ → Ω → Hamiltonian
  t : ℕ → ℝ
  ht : ∀ i, 0 < t i
  a : RealAxis.HeatSymbol
  δ : ℝ
  positive : 0 < δ
  small : δ ≤ 1/8
  near : Near a δ
  reference : ∀ k, a.ω k ≤ 3/2*massiveFrequency 1 k
  path : Path A t last
  principal : 3/4 ≤ path.initial.c
  clipped : ∀ ω, t 0 * ‖path.initial.V ω‖ ≤ 1/8
  times : ∀ i < last, t i ≤ t (i+1) ∧ t (i+1) ≤ (1+δ/2)*t i
  n : ℝ
  large : 0 < n ∧ 5120 ≤ δ*n^2 ∧ 8*(5*δ+40*(1/8)) ≤ n^2
  error : 16*(1/n^2+4*Real.exp (-(n^2)/3200))^2 ≤ δ
  unit : ∀ i ≤ last, t i ≤ 1
  truncate : ∀ i < last, ∀ ω, Truncated (path.change i ω) n
  geometry : ∀ i < last, ∀ ω, Nonempty (Boxes (path.change i ω) a (form (A i ω)) δ)

namespace Run
variable (x : Run Ω)

theorem close (i : ℕ) (hi : i < x.last) (ω : Ω) : (x.path.change i ω).close x.δ := by
  have h := (x.truncate i hi ω).estimate (x.ht _) x.large.1
  have hv := h.trans (add_le_add (div_le_div_of_nonneg_right
    (x.unit (i+1) hi) (sq_nonneg _)) le_rfl)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by norm_num : (0:ℝ) ≤ 16)).trans x.error

def evolution (ω : Ω) :
    Evolution x.a (fun i => form (x.A i ω)) x.t x.δ x.last where
  L := ‖x.path.initial.V ω‖
  hd := x.positive
  small := by linarith only [x.small]
  ht := x.ht
  initial u := by
    refine le_trans ?_ (start (x.path.initial.principal ω) (x.ht 0)
      (x.clipped ω) x.principal x.reference u)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith only [x.small]) (x.ht 0).le) (mass_nn u)
  kinetic := kinetic_start (x.path.initial.principal ω) x.principal
  change i := x.path.change i ω
  close i hi := x.close i hi ω
  times := x.times
  update i hi := x.path.add i hi ω
  split i hi hg := by
    let h := (x.geometry i hi ω).some
    exact h.split (x.ht _) x.positive hg (fun j =>
      (x.truncate i hi ω).spread (h.core_meas j) (h.enlarged_meas j) (h.separation j))
  earlier i hi := by
    have hh (j) (hj : j ≤ i) : x.t (j+1) ≤ 2*x.t j :=
      (x.times j (hj.trans_lt hi)).2.trans (mul_le_mul_of_nonneg_right
        (by linarith only [x.small]) (x.ht j).le)
    exact Radii.earlier_sq (x.ht _) hh x.positive (norm_nonneg _)
      ((mul_comm _ _).trans_le (x.clipped ω)) (x.path.change i ω).pos.le
      x.large.1 x.large.2.1 x.large.2.2 (x.truncate i hi ω).time.le

def Covers (k : ℕ) (r : ℝ) : Prop :=
  k ≤ x.last ∧ x.t k ≤ r^2 ∧ r^2 ≤ (1+x.δ/2)*x.t k

theorem lower {k : ℕ} {r : ℝ} (hc : x.Covers k r) (ω : Ω) :
    Lower x.a (form (x.A k ω)) (r^2) x.δ :=
  (x.evolution ω).at_radius hc.1 hc.2.1 hc.2.2

private theorem scale_gap {δ t z w : ℝ} (ht : 0 < t)
    (h : δ/t*z ≤ w) : δ*z ≤ t*w := by
  rw [div_mul_eq_mul_div,div_le_iff₀ ht] at h
  exact h.trans_eq (mul_comm _ _)

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}

def endpoints {k : ℕ} (hr : x.Covers k (s.r i)) (hd : x.Covers x.last (s.d i))
    (hB : 2/x.δ*(1+gapCost x.δ) ≤ r.B) :
    Gaps r i (x.A k) (x.A x.last) where
  δ := x.δ
  positive := x.positive
  allowance := hB
  symbol := x.a
  left := x.path.random k hr.1
  right := x.path.random x.last le_rfl
  real := x.path.real k hr.1
  final_real := x.path.real x.last le_rfl
  initial ω u := by
    have h := x.lower hr ω u
    rw [level,corr_radius x.a (s.hr i)] at h
    rw [RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_re]
    exact scale_gap (sq_pos_of_pos (s.hr i)) h
  increase ω u := (x.evolution ω).increase hr.1 le_rfl u
  terminal ω u := by
    have ht := sq_pos_of_pos (s.hd i)
    have h := x.near.half x.positive (by linarith only [x.small]) ht (u:UnitTorusL2)
      (q := form (x.A x.last ω) u) (x.lower hd ω u)
    rw [inner_add_left,Complex.add_re]
    exact scale_gap ht h

end Run

/-- The measured operators are the two members of a single run at
the last scheduled changes before the observation radius and cap. -/
structure Bridge {c : ℝ} {s : Schedule c} (r : Rates s.budget) (i : ℕ)
    (A B : Ω → Hamiltonian) where
  run : Run Ω
  k : ℕ
  left : run.A k = A
  right : run.A run.last = B
  observe : run.Covers k (s.r i)
  cap : run.Covers run.last (s.d i)
  allowance : 2/run.δ*(1+gapCost run.δ) ≤ r.B

def Bridge.gaps {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
    {A B : Ω → Hamiltonian} (h : Bridge r i A B) : Gaps r i A B := by
  obtain ⟨run,k,rfl,rfl,ho,hc,hB⟩ := h
  exact run.endpoints ho hc hB

end Critical.Screen

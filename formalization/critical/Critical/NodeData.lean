import Critical.NodeScales
import Critical.Construction

/-! The two damped grids in a common system of units. Only positive
pairs need a comparison along a chain of cell insertions. -/
noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset FixedMass PAM4D
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1200000

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Law} {record : ℝ}

def observation (s : Schedule c) (i : ℕ) (A : Ω → Hamiltonian) (j k : ℕ) (ω : Ω) : ℝ :=
  entry (s.data i).e (nodes (s.data i) (s.scalar i) A j k ω)

def reading (s : Schedule c) (i : ℕ) (ρ : ProbabilityMeasure Ω) (A : Ω → Hamiltonian) :=
  ((s.data i).K⁻¹)^2 *
    ((∫ ω, observation s i A 0 0 ω ∂(ρ : Measure Ω)) - (s.data i).K)

def Inserts (r : Rates s.budget) (i : ℕ) (ν ρ : ProbabilityMeasure Ω)
    (A B : Ω → Hamiltonian) : Prop :=
  ∀ j ∈ range (s.data i).n, ∀ k ∈ range (s.data i).n,
    Nonempty (ExtraLift ν ρ (observation s i A (j+1) (k+1))
      (observation s i B (j+1) (k+1)) (r.liftCost i))

def Auxiliary (r : Rates s.budget) (i : ℕ) (A : Ω → Hamiltonian) : Prop :=
  ∀ j ∈ range (s.data i).n, ControlLine (s.data i) (s.scalar i) (r.aux i) A (j+1)

structure NodeData (Ω : Type*) [MeasurableSpace Ω] (r : Rates s.budget) (i : ℕ)
    (μ : Law) (record : ℝ) where
  ν : ProbabilityMeasure Ω
  ρ : ProbabilityMeasure Ω
  kernel : Ω → Fourier
  measurable : Measurable kernel
  law : (ν : Measure Ω).map kernel = (μ : Measure Fourier)
  left : Ω → Hamiltonian
  right : Ω → Hamiltonian
  left_aux : Auxiliary r i left
  right_aux : Auxiliary r i right
  final : EndLine (s.data i) (s.scalar i) (r.final i) right
  normalization : record = -((s.data i).b^(1/4:ℝ))*reading s i ρ right
  positive : Inserts r i ν ρ left right
  bad : Set Ω
  bad_meas : MeasurableSet bad
  rare : (ν : Measure Ω).real bad ≤ r.B*Real.exp ((-r.t/2)*scale i)
  good : ∀ ω ∉ bad, ∃ U V : Operator, kernel ω = kernel16 U ∧
    U.adjoint = U ∧ V.adjoint = V ∧ IsDomainInverse (left ω) V ∧ ‖U-V‖ ≤ r.tolerance i

namespace NodeData
variable (x : NodeData Ω r i μ record)

def original (j : ℕ) := nodes (s.data i) (s.scalar i) x.left j 0

def pair : DampedPair (s.data i) x.ν x.original (reading s i x.ρ x.right) where
  ρ := x.ρ
  left := nodes (s.data i) (s.scalar i) x.left
  right := nodes (s.data i) (s.scalar i) x.right
  left_zero _ := rfl
  right_zero := rfl
  h := s.scalar i
  hpos := s.scalar_pos i
  auxBound := r.aux i
  finalBound := r.final i
  left_aux j hj := (x.left_aux j hj).line
  right_aux j hj := (x.right_aux j hj).line
  final := x.final.line
  τ := r.liftCost i
  compare j hj k hk := (x.positive j hj k hk).some.bound

theorem estimates : r.At i x.pair x.bad (r.tolerance i) (r.aux i) :=
  r.estimates i x.pair rfl rfl rfl rfl x.rare

local notation "p" => (s.data i)
def evaluation (hb : gain (p).b (p).K * (weightSum (p).n *
    ((p).sampleLip * r.tolerance i + (x.ν : Measure Ω).real x.bad * ((p).sampleBound + r.aux i))) +
      |-((p).b^(1/4:ℝ))| * x.pair.error ≤ Real.exp (-r.rate*scale i)) :
    Evaluation Ω p μ record (Real.exp (-r.rate*scale i)) where
  ν := x.ν
  kernel := x.kernel
  measurable := x.measurable
  law := x.law
  screened := x.left
  damped j ω := grid p (s.scalar i) (x.left ω) j 0
  Z := x.original
  perturb j _ ω := grid_zero p (s.scalar i) (x.left ω) (j+1)
  inverse j hj ω := ((x.left_aux j hj).regular 0 (Nat.zero_le _) ω).some.resolved_spec.1
  entry_meas j hj := (x.left_aux j hj).measurable 0 (Nat.zero_le _)
  V := r.aux i
  Z_bound j hj := (x.left_aux j hj).line.bound 0 (Nat.zero_le _)
  bad := x.bad
  bad_meas := x.bad_meas
  δ := r.tolerance i
  δpos := r.tolerance_nonneg i
  good ω hω := by
    obtain ⟨U,V,he,hu,hv,hi,hb'⟩ := x.good ω hω
    rw [he]
    exact ⟨V,hi,ReadoutHeat.good (s.hr i) hu hv hb'⟩
  a := reading s i x.ρ x.right
  normalization := x.normalization
  pair := x.pair
  budget := hb

end NodeData

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

def toNodes (r : Rates s.budget) (Ω : Type*) [MeasurableSpace Ω]
    (h : ∀ (k : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
      Tendsto k atTop S.cutoff → Tendsto a atTop (𝓝 m) →
      ∀ᶠ i in atTop, ∀ᶠ n in atTop,
        Nonempty (NodeData Ω r i (e (S.coarse i (S.data (k n) (a n) i)))
          (S.mass i (S.data (k n) (a n) i)))) :
    DampedNodes e S c Ω where
  data := s.data
  sizes := s.budget.sizes
  comparison := by
    refine ⟨r.rate,1,r.rate_pos,zero_le_one,?_⟩
    intro k a m hk ha
    filter_upwards [r.eventually Ω,h k a m hk ha] with i hi hn
    filter_upwards [hn] with n hx
    rw [one_mul]
    exact ⟨hx.some.evaluation (hi hx.some.estimates)⟩

end Critical.Readout

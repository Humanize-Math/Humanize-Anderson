import Critical.MaskedStages
import Critical.MaskedDamping
import Critical.PrefixCost
import Critical.DampingCharge

/-! Follow a prefix at positive damping using the very same masks as
the trace comparison at damping one. The integrability of the nuclear
distance to the initial inverse is derived for all prefix masks. -/
noncomputable section
namespace Critical.Modes.Insertions
open PAM4D FixedMass Readout MeasureTheory Filter ShortTest
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A : Ω → Hamiltonian} {N C β : ℝ} (p : Insertions μ A N C β)

def inverse (σ : ℝ) (i : ℕ) (x : Cells.Mask (p.cells i)) :=
  ((p.layer i).sample x).atDamping σ

def start (σ : ℝ) (i : ℕ) := (p.layer i).start.atDamping σ

theorem inverse_empty (σ : ℝ) (i : ℕ) : p.inverse σ i (fun _ => false) = p.start σ i := by
  rw [inverse,CutLayer.sample_empty]
  rfl

theorem single {σ : ℝ} (hσ : 0 < σ) (i : ℕ) (x y : Cells.Mask (p.cells i)) :
    (∀ ω, Nuclear (p.inverse σ i x ω - p.inverse σ i y ω)) ∧
    Integrable (fun ω => nuc (p.inverse σ i x ω - p.inverse σ i y ω)) μ := by
  let l := (p.layer i).layer μ
  have hn := fun ω => (l.difference x y ω).nuclear
  refine ⟨fun ω => ((l.S x).atDamping_nuclear (l.S y) σ hσ (l.same x y) ω (hn ω)).1,?_⟩
  exact (l.S x).atDamping_cost_integrable (l.S y) σ hσ (l.same x y) hn
    l.integrable (fun ω => (l.difference x y ω).nuc_le)

structure Prefix (σ : ℝ) (m : ℕ) (H : ℝ) where
  pos : 0 < σ
  stop : m ≤ p.k
  v : ℝ
  hv : 0 < v
  join : ∀ i < m, ∀ ω, ((p.layer i).sample (fun _ => true)).A ω =
    (p.layer (i+1)).start.A ω
  loss : Loss
  count : (m:ℝ) ≤ loss.K*N
  small : loss.amount σ v N (C*Real.exp (4*β*N)) ≤ H
  sites : ∀ i < m, ∀ t ∈ Set.Icc (0:ℝ) 1,
    loss.Local σ v N (p.layer i).t (traceMean μ (((p.layer i).layer μ).level.Y N))
      (siteMean μ (p.inverse σ i)) t

namespace Prefix
variable {p} {σ H : ℝ} {m : ℕ} (q : p.Prefix σ m H)
include q

theorem match_inverse (i : ℕ) (hi : i < m) :
    p.inverse σ i (fun _ => true) = p.inverse σ (i+1) (fun _ => false) := by
  rw [inverse_empty]
  funext ω
  have hu := ((p.layer i).sample (fun _ => true)).atDamping_spec σ q.pos ω
  rw [q.join i hi ω] at hu
  exact hu.unique ((p.layer (i+1)).start.atDamping_spec σ q.pos ω)

theorem distance (i : ℕ) (hi : i ≤ m) (x : Cells.Mask (p.cells i)) :
    (∀ ω, Nuclear (p.start σ 0 ω - p.inverse σ i x ω)) ∧
      Integrable (fun ω => nuc (p.start σ 0 ω - p.inverse σ i x ω)) μ := by
  rw [← inverse_empty]
  exact prefix_cost (p.inverse σ) m q.match_inverse
    (fun j _ y => ((p.layer j).sample y).atDamping_measurable σ)
    (fun j _ => p.single q.pos j) i hi x

def path (v : Ω → LowProject.Basis) (e : Ω → ℕ → ℝ)
    (mem : ∀ ω j, v ω j ∈ UnitTorusDomain)
    (eig : ∀ ω j, A ω ⟨v ω j,mem ω j⟩ = (e ω j:ℂ) • v ω j) :
    NuclearPath μ (p.start σ 0) (p.start σ m) (p.chain v e mem eig) H where
  large := by linarith only [p.ready.2.1]
  m := m
  stop := q.stop
  R := p.inverse σ
  initial := p.inverse_empty _ _
  finish := p.inverse_empty _ _
  join := q.match_inverse
  nuclear i hi x := (q.distance i hi x).1
  integrable i hi x := (q.distance i hi x).2
  single i _ x y := (p.single q.pos i x y).2
  a _ := q.loss.dampCost σ q.v N
  r _ := Real.exp (-N)
  pos _ _ := q.loss.charge_nonneg p.ready.2.1 σ q.v
  sites i hi t ht := Loss.charge (q.sites i hi t ht) q.hv p.ready.2.1
  total := by
    have hc : 0 ≤ C := by
      have hh := p.amplitude
      have hH : 0 ≤ p.H := by linarith only [p.hH]
      have hβ := p.ready.1
      refine le_trans ?_ hh
      unfold FinalTrace.allowance
      positivity
    exact (Loss.charge_sum p.ready.2.1 (mul_nonneg hc (Real.exp_pos _).le) q.count).trans q.small

end Prefix
end Critical.Modes.Insertions

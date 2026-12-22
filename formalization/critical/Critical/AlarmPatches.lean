import Critical.AlarmRegional
import FixedMass.PhysicalCoarseMeshAmplitude
import FixedMass.PhysicalCoarseMeshStripVariance

/-! A physical cell is integrated in its first coordinate. Its regional
version may only depend on noise within distance D of its centre. Both
the size and the truncation loss are weighted by the local test bound. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {t : ℝ} {ht : 0 < t} {V : Z → UnitTorusOperator}
  {ψ : C(UnitTorus × UnitTorus,ℝ)} {ρ D M E r A : ℝ}

structure Patches (μ : Measure Z) (V : Z → UnitTorusOperator) (ht : 0 < t)
    (ψ : C(UnitTorus × UnitTorus,ℝ)) (ρ D M E : ℝ) where
  measurable : ∀ u, Measurable (fun z => V z u)
  read : PhysicalCoarseCell ρ ψ → Z → ℝ
  observed : ∀ a, Measurable (read a)
  size : 0 ≤ M
  small : 0 ≤ E
  amplitude : ∀ a z, |read a z| ≤ a.weight*M
  error : ∀ a z, |physicalFullKernelCellPairing ht V ψ a.source z - read a z| ≤ a.weight*E
  independent : ∀ {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    (a : ∀ i, K i → PhysicalCoarseCell ρ ψ),
    Pairwise (Disjoint on (fun i => ⋃ k, Metric.closedBall (a i k).centre D)) →
    iIndepFun (fun i z => ∑ k, read (a i k) z) μ

namespace Patches

variable {I C : Type} [Fintype I] [Fintype C] {J : C → Type} [∀ c, Fintype (J c)]
  (p : Patches μ V ht ψ ρ D M E)
  {K : I ⊕ Sigma J → Type} [∀ i, Fintype (K i)]
  (a : ∀ i, K i → PhysicalCoarseCell ρ ψ)

def boxes {B d : ℝ} (hB : 0 ≤ B)
    (hDis : Pairwise (Disjoint on fun u : Sigma K => (a u.1 u.2).source))
    (hCover : ∀ x, ∃ u : Sigma K, x ∈ (a u.1 u.2).source)
    (hX : Pairwise (Disjoint on fun i : I => ⋃ k, Metric.closedBall (a (.inl i) k).centre D))
    (hY : ∀ c, Pairwise (Disjoint on fun j : J c =>
      ⋃ k, Metric.closedBall (a (.inr ⟨c,j⟩) k).centre D))
    (ha : ∀ i, ∑ k, (a i k).weight*M ≤ B/2)
    (hd : 2*(∑ i, ∑ k, (a i k).weight*E) ≤ d) :
    Regional μ (physicalFullKernelCellPairing ht V ψ univ) I J B d where
  full i z := ∑ k, physicalFullKernelCellPairing ht V ψ (a i k).source z
  part i z := ∑ k, p.read (a i k) z
  gap i := ∑ k, (a i k).weight*E
  split := by
    funext z
    have hh := sum_physicalFullKernelCellPairing_partition ht V ψ
      (fun u : Sigma K => (a u.1 u.2).source) (fun u => (a u.1 u.2).measurable_source)
      hDis hCover z
    rw [Fintype.sum_sigma] at hh
    simpa only [physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ] using hh.symm
  measurable i := Finset.measurable_sum _ fun k _ =>
    measurable_physicalFullKernelCellPairing ht V p.measurable ψ (a i k).source
  observed i := Finset.measurable_sum _ fun k _ => p.observed (a i k)
  interior := p.independent (fun i => a (.inl i)) hX
  boundary c := p.independent (fun j => a (.inr ⟨c,j⟩)) (hY c)
  size := hB
  amplitude i z := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ => p.amplitude (a i k) z).trans (ha i))
  positive i := Finset.sum_nonneg fun k _ => mul_nonneg (a i k).weight_nonneg p.small
  error i z := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => p.error (a i k) z)
  total := hd

end Patches

namespace Tile

variable {n m s : ℕ} (c : CoarseBoxIndex n → CoarseColour)

def forget : Sigma (CoarseColouredBoxes c) ≃ CoarseBoxIndex n where
  toFun j := j.2.1
  invFun j := ⟨c j,⟨j,rfl⟩⟩
  left_inv := by rintro ⟨j,k,hk⟩; cases hk; rfl
  right_inv _ := rfl

def stripe (V : Z → UnitTorusOperator) (ht : 0 < t) (ψ : C(UnitTorus × UnitTorus,ℝ))
    (m s : ℕ) (u : CoarseBoxIndex n) :=
  physicalFullKernelCellPairing ht V ψ (physicalCoarseStripSource (m := m) (s := s) u)

omit [MeasurableSpace Z] in
theorem sum_stripe (hn : 0 < n) (hm : 0 < m) (V : Z → UnitTorusOperator)
    (ht : 0 < t) (ψ : C(UnitTorus × UnitTorus,ℝ)) (j : Sigma (CoarseColouredBoxes c)) :
    let b : CoarseCoreStripBoxes c := .inr j
    (fun z => ∑ k : CoarseCoreStripCells m s b, physicalFullKernelCellPairing ht V ψ
      (unitCoarseGridSource (n*m) (coarseCoreStripGridIndex c m s ⟨b,k⟩)) z) =
      stripe V ht ψ m s (forget c j) := by
  rcases j with ⟨j,k,hk⟩
  intro b
  let S (i : CoarseStripIndex m s) :=
    unitCoarseGridSource (n*m) (unitCoarseBoxCellEquiv n m (k,i.1))
  have hd : Pairwise (Disjoint on S) := by
    intro i i' hi
    apply (unitCoarseGrid_partition (Nat.mul_pos hn hm)).1
    intro he
    exact hi (Subtype.ext (congrArg Prod.snd ((unitCoarseBoxCellEquiv n m).injective he)))
  exact funext (sum_physicalFullKernelCellPairing_union ht V ψ S
    (fun _ => measurableSet_unitCoarseGridSource _ _) hd)

theorem stripe_variance {v : ℝ} {Y : Sigma (CoarseColouredBoxes c) → Z → ℝ}
    (hY : ∀ j, Y j = stripe V ht ψ m s (forget c j))
    (h : ProbabilityTheory.variance (fun z => ∑ u : CoarseBoxIndex n, stripe V ht ψ m s u z) μ ≤ v)
    (h' : (∑ u : CoarseBoxIndex n, ProbabilityTheory.variance (stripe V ht ψ m s u) μ) ≤ v) :
    ProbabilityTheory.variance (fun z => ∑ j, Y j z) μ ≤ v ∧
      (∑ j, ProbabilityTheory.variance (Y j) μ) ≤ v := by
  have he : Y = (stripe V ht ψ m s) ∘ forget c := funext hY
  rw [he]
  refine ⟨?_,?_⟩
  · have hh (z : Z) := (forget c).sum_comp (fun j => stripe V ht ψ m s j z)
    exact (congrArg (fun f => ProbabilityTheory.variance f μ) (funext hh)).trans_le h
  · exact ((forget c).sum_comp (fun j => ProbabilityTheory.variance (stripe V ht ψ m s j) μ)).trans_le h'

end Tile
end Critical.Shield.Alarm

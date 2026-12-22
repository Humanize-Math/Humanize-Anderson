import PaperAlignment.SingleWaveTrial
import PaperAlignment.SingleWaveMask
import Critical.NodeCell
import Critical.NodeLayer

/-! Return to the law of the physical sample, simultaneously for arbitrary mask density and two positive grid nodes. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable (f₀ : RealVector)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β n L B : ℝ} {q : Plan β}
  (m : Method q.setup) {m₀ : ℕ} (r : Mesh q.setup (scale m₀) (micro L B i))
  (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {c₀ : ℝ} (e : Schedule c₀) (u v : ℕ) {rr : Rates e.budget} (p : Activation rr)
  (o : ActiveRadius e.β (scale m₀))

theorem wave_cell (hs : Node.Small e m₀) (hu : u ∈ Finset.range e.n)
    (hj : j < r.k) (hn' : 1 ≤ n) (hc : 704 ≤ p.C)
    (hcount : ((r.tiles j).n:ℝ) ≤ Real.exp (5*o.n))
    (ha : ∀ t, (supply P).real (m.active W φ i r B c d a hn j t) ≤ o.p)
    (ht : ∀ t, m.WaveSite f₀ W φ i r c hn j t hp e m₀ u v o d a p) :
    Nonempty (WaveMask f₀ p m₀ o (m.actualWave f₀ W φ i r B c d a hn j e m₀ u v) p₀) := by
  let l := m.staged i r B c d a hn j j
  let R (z : Cells.Mask (r.tiles j).n × Tape j) := Node.resolvent e m₀ u v (l.sample z.1) z.2
  have hm := Node.overlap_pos q.spread (scale_pos m₀)
  let h := (r.tiles j).expanded (r.pos (j+1)) (r.unit (j+1) hj) (mul_pos q.spread (scale_pos m₀))
  refine ⟨{
    S := World j (r.tiles j).n
    T := Cells.Mask (r.tiles j).n × Tape j
    η := m.world W φ i r j n hp
    ξ := m.referenceWorld W φ i r j hp
    D := m.trigger i r B c d a hn j
    refresh := fun _ => baseline
    activation := m.trigger_measurable i r B c d a hn j
    measurable := fun _ => measurable_baseline
    law := fun _ => m.baseline_law W φ i r j n hp
    independent := fun t => m.trigger_independent W φ i r B c d a hn j t hp hn' hj
    probability := fun t => (m.trigger_probability W φ i r B c d a hn j t hp).trans_le (ha t)
    E := (r.tiles j).region (q.R*scale m₀)
    M := Node.overlap q.R (scale m₀)
    nonnegative := hm.le
    regions := h.measurable
    multiplicity := h.overlap
    W := Node.field e m₀ u
    R := R
    U := (Node.overlap q.R (scale m₀))⁻¹
    norm := Node.bounded_addend e m₀ u hs hu
    nonneg := inv_nonneg.mpr hm.le
    allowance := Node.pay_overlap q.spread (scale_pos m₀) hc
    inverse := fun z => Node.norm_res z.2 e m₀ u v (l.sample z.1)
    weight_measurable := ?_
    count := hcount
    single := ?_ }⟩
  · intro t
    let F (x : Cells.Mask (r.tiles j).n) (ω : Tape j) :=
      ExtraLift.localSq (h.E t) f₀.vec (Node.field e m₀ u)
        (Node.resolvent e m₀ u v (l.sample x) ω) (o.w/e.d m₀)
    change Measurable (Function.uncurry F)
    apply Seed.joint
    exact fun x => Node.measured_mass e m₀ u v (l.sample x) _ _ _ (h.measurable t)
  · intro t
    have h' (z : World j (r.tiles j).n) :
        (m.trigger i r B c d a hn j t).indicator (fun _ => (1:ℝ)) z =
        (m.event i r B c d a hn j t).indicator (fun _ => (1:ℝ)) (z.2.2 t) := by
      by_cases hz : z ∈ m.trigger i r B c d a hn j t
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z.2.2 t ∈ m.event i r B c d a hn j t from hz)]
      · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem (show z.2.2 t ∉ m.event i r B c d a hn j t from hz)]
    simp_rw [h']
    exact ht t


open Collar.Node

variable {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem wave_layer (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ (scale m₀) i n L B)
    (basis : m.ReadyBasis φ L B) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (ht : Small e m₀) (h₁ : u ∈ Finset.range e.n) (hv : v ∈ Finset.range e.n)
    (hu : r.t (j+1) ≤ (e.d m₀)^2) (ho : o.w^2 = r.t (j+1))
    (hf : multiplier uniformCost q.δ*n^58 ≤ (Node.overlap q.R (scale m₀))⁻¹*(scale m₀)^p.p)
    (hc : Large (4*q.R) uniformCost q.δ n)
    (hN : 1 ≤ scale m₀) (hK : p.K ≤ 6) (hC : 704 ≤ p.C) (hon : o.n ≤ 2*scale m₀)
    (C : Constants m (enlarge (m.separation φ L B))) (htune : C.tuned n)
    (hcount : ((r.tiles j).n:ℝ) ≤ Real.exp (5*o.n))
    (hr : ∀ {p₀ : ℝ}, p₀ ∈ Set.Icc (0:ℝ) 1 → ∀ {t : Fin (r.tiles j).n}
      (z : Parametrization (m.pairLaw W φ i r j t n p₀)),
      z.ν.real (m.rejected W φ i r B j z) ≤ Real.exp (-179*scale m₀))
    (ha : ∀ t, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j t) ≤ o.p) :
    ∀ p₀ ∈ Set.Icc (0:ℝ) 1, Nonempty (WaveMask f₀ p m₀ o
      (m.actualWave f₀ W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j e m₀ u v) p₀) := by
  intro p₀ hp
  refine m.wave_cell f₀ W φ i r c _ _ hn j hp e u v p o ht h₁ hj hg.rate.large hC hcount ha ?_
  intro t
  obtain ⟨z,⟨π,hπ,hz,he⟩,h₀,hL,_,hx⟩ := m.joint_certificate W φ i r c hn j hG hl hb hg
    basis hk hm hj C htune hp t
  exact m.single_wave_trial f₀ W φ i r c hn j t hp hG e m₀ u v o z hl hb hg basis.spread hk hm hj hd ht hv hu
    ho hf hc hN rfl hK hon π hπ hz he h₀ hL (hr hp z) hx

end Critical.Shield.Method
